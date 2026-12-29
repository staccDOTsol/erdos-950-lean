/-
Erdos Problem #950 (de Bruijn-Erdos-Turan function f(n) = sum_{p < n} 1/(n - p)).

Target: `FormalConjectures/ErdosProblems/950.lean` (open problem; zero prior
formal proof PRs). Related issue #9191 discusses the second moment
sum_{n < x} f(n)^2 ~ x.

This zero-import Lean 4.37.1 file builds exact rational arithmetic `Q` from
scratch and proves:
1. `f_le_harmonic`: for all `n >= 2`, `f n <= H (n - 2)` (since `1` is not prime).
2. `f_ge_inv_gap`: for every prime `p < n`, `1 / (n - p) <= f n`.
3. `f_succ_prime_ge_one`: for every prime `p`, `1 <= f (p + 1)`.
4. `erdos950_first_moment`: exact double-sum identity
   `sum_{n < x} f(n) == sum_{p < x} H(x - 1 - p)` for all `x`.
5. `pair_telescoping`: exact partial-fraction telescoping identity
   `d * sum_{k=1}^{M} 1/(k*(k+d)) == H M + H d - H (M + d)` for all `d >= 1, M >= 0`,
   the exact algebraic kernel of the second-moment off-diagonal sum.
6. `erdos950_f_small`: exact values `f 3 == 1`, `f 4 == 3/2`, `f 5 == 5/6`,
   `f 6 == 19/12`, `f 7 == 19/20`, `f 8 == 17/10`, and `f 5 < 1`.
-/

/-- Exact unreduced rational number with strictly positive denominator. -/
structure Q where
  num : Int
  den : Nat
  hden : 0 < den

namespace Q

def eq (a b : Q) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)

def le (a b : Q) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def lt (a b : Q) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

def zero : Q := ⟨0, 1, by omega⟩

def one : Q := ⟨1, 1, by omega⟩

def ofNat (n : Nat) : Q := ⟨(n : Int), 1, by omega⟩

def invNat (k : Nat) (hk : 0 < k) : Q := ⟨1, k, hk⟩

def add (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def neg (a : Q) : Q := ⟨-a.num, a.den, a.hden⟩

def sub (a b : Q) : Q := add a (neg b)

def mul (a b : Q) : Q := ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.hden b.hden⟩

private theorem den_pos_int (a : Q) : (0 : Int) < (a.den : Int) := by
  have := a.hden; omega

theorem eq_refl (a : Q) : eq a a := rfl

theorem eq_symm {a b : Q} (h : eq a b) : eq b a := h.symm

theorem eq_trans {a b c : Q} (hab : eq a b) (hbc : eq b c) : eq a c := by
  unfold eq at *
  have hb : (0 : Int) < (b.den : Int) := den_pos_int b
  have hmul : (a.num * (c.den : Int)) * (b.den : Int) =
      (c.num * (a.den : Int)) * (b.den : Int) := by
    calc (a.num * (c.den : Int)) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = (c.num * (a.den : Int)) * (b.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right (by omega) hmul

theorem add_comm (a b : Q) : eq (add a b) (add b a) := by
  unfold eq add
  dsimp
  rw [Int.add_comm, Int.mul_comm (b.den : Int) (a.den : Int)]

theorem add_zero (a : Q) : eq (add a zero) a := by
  unfold eq add zero
  dsimp
  rw [Int.mul_one, Int.zero_mul, Int.add_zero, Int.mul_one]

theorem zero_add (a : Q) : eq (add zero a) a :=
  eq_trans (add_comm zero a) (add_zero a)

theorem add_congr {a1 a2 b1 b2 : Q} (ha : eq a1 a2) (hb : eq b1 b2) :
    eq (add a1 b1) (add a2 b2) := by
  unfold eq add at *
  dsimp
  have h1 : (a1.num * (b1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) =
      (a2.num * (b2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by
    calc (a1.num * (b1.den : Int)) * ((a2.den : Int) * (b2.den : Int))
        = (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by
            rw [Int.mul_assoc, ← Int.mul_assoc (b1.den : Int) (a2.den : Int),
                Int.mul_comm (b1.den : Int) (a2.den : Int),
                Int.mul_assoc (a2.den : Int) (b1.den : Int),
                ← Int.mul_assoc a1.num (a2.den : Int)]
      _ = (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by rw [ha]
      _ = (a2.num * (b2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by
            rw [Int.mul_assoc a2.num (a1.den : Int),
                ← Int.mul_assoc (a1.den : Int) (b1.den : Int),
                Int.mul_comm (a1.den : Int) (b1.den : Int),
                Int.mul_assoc (b1.den : Int) (a1.den : Int),
                Int.mul_comm (a1.den : Int) (b2.den : Int),
                ← Int.mul_assoc (b1.den : Int) (b2.den : Int),
                Int.mul_comm (b1.den : Int) (b2.den : Int),
                Int.mul_assoc (b2.den : Int) (b1.den : Int),
                ← Int.mul_assoc a2.num (b2.den : Int)]
  have h2 : (b1.num * (a1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) =
      (b2.num * (a2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by
    calc (b1.num * (a1.den : Int)) * ((a2.den : Int) * (b2.den : Int))
        = (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_comm (a2.den : Int) (b2.den : Int),
                ← Int.mul_assoc (a1.den : Int) (b2.den : Int),
                Int.mul_comm (a1.den : Int) (b2.den : Int),
                Int.mul_assoc (b2.den : Int) (a1.den : Int),
                ← Int.mul_assoc b1.num (b2.den : Int)]
      _ = (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by rw [hb]
      _ = (b2.num * (a2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by
            rw [Int.mul_assoc b2.num (b1.den : Int),
                ← Int.mul_assoc (b1.den : Int) (a1.den : Int),
                Int.mul_comm (b1.den : Int) (a1.den : Int),
                Int.mul_assoc (a1.den : Int) (b1.den : Int),
                Int.mul_comm (b1.den : Int) (a2.den : Int),
                ← Int.mul_assoc (a1.den : Int) (a2.den : Int),
                Int.mul_comm (a1.den : Int) (a2.den : Int),
                Int.mul_assoc (a2.den : Int) (a1.den : Int),
                ← Int.mul_assoc b2.num (a2.den : Int)]
  rw [Int.add_mul, Int.add_mul, h1, h2]

theorem add_assoc (a b c : Q) : eq (add (add a b) c) (add a (add b c)) := by
  unfold eq add
  dsimp
  rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
  have t1 : a.num * (b.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
      a.num * ((b.den : Int) * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by
    rw [Int.mul_assoc a.num (b.den : Int) (c.den : Int),
        Int.mul_assoc (a.den : Int) (b.den : Int) (c.den : Int)]
  have t2 : b.num * (a.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
      b.num * (c.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by
    rw [Int.mul_assoc b.num (a.den : Int) (c.den : Int),
        Int.mul_comm (a.den : Int) (c.den : Int),
        ← Int.mul_assoc b.num (c.den : Int) (a.den : Int),
        Int.mul_assoc (a.den : Int) (b.den : Int) (c.den : Int)]
  have t3 : c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
      c.num * (b.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by
    rw [Int.mul_comm (a.den : Int) (b.den : Int),
        ← Int.mul_assoc c.num (b.den : Int) (a.den : Int),
        ← Int.mul_assoc (a.den : Int) (b.den : Int) (c.den : Int)]
    rw [Int.mul_comm (b.den : Int) (a.den : Int)]
  rw [t1, t2, t3, Int.add_assoc, Int.add_mul, Int.add_mul]

theorem le_refl (a : Q) : le a a := Int.le_refl _

theorem le_trans {a b c : Q} (hab : le a b) (hbc : le b c) : le a c := by
  unfold le at *
  have hb : (0 : Int) < (b.den : Int) := den_pos_int b
  have h1 : (a.num * (b.den : Int)) * (c.den : Int) ≤ (b.num * (a.den : Int)) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hab (by have := c.hden; omega)
  have h2 : (b.num * (c.den : Int)) * (a.den : Int) ≤ (c.num * (b.den : Int)) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hbc (by have := a.hden; omega)
  have hmid : (b.num * (a.den : Int)) * (c.den : Int) = (b.num * (c.den : Int)) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  rw [hmid] at h1
  have htot := Int.le_trans h1 h2
  have hL : (a.num * (b.den : Int)) * (c.den : Int) = (a.num * (c.den : Int)) * (b.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (c.den : Int), ← Int.mul_assoc]
  have hR : (c.num * (b.den : Int)) * (a.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  rw [hL, hR] at htot
  exact Int.le_of_mul_le_mul_right htot hb

theorem le_of_eq {a b : Q} (h : eq a b) : le a b := by
  unfold eq le at *
  omega

theorem add_le_add {a b c d : Q} (hab : le a b) (hcd : le c d) :
    le (add a c) (add b d) := by
  unfold le add at *
  dsimp
  rw [Int.add_mul, Int.add_mul]
  have h1 : (a.num * (c.den : Int)) * ((b.den : Int) * (d.den : Int)) ≤
      (b.num * (d.den : Int)) * ((a.den : Int) * (c.den : Int)) := by
    have hmul := Int.mul_le_mul_of_nonneg_right hab
      (Int.mul_nonneg (Int.le_of_lt (den_pos_int c)) (Int.le_of_lt (den_pos_int d)))
    have hL : (a.num * (b.den : Int)) * ((c.den : Int) * (d.den : Int)) =
        (a.num * (c.den : Int)) * ((b.den : Int) * (d.den : Int)) := by
      rw [Int.mul_assoc, ← Int.mul_assoc (b.den : Int) (c.den : Int),
          Int.mul_comm (b.den : Int) (c.den : Int),
          Int.mul_assoc (c.den : Int) (b.den : Int), ← Int.mul_assoc a.num (c.den : Int)]
    have hR : (b.num * (a.den : Int)) * ((c.den : Int) * (d.den : Int)) =
        (b.num * (d.den : Int)) * ((a.den : Int) * (c.den : Int)) := by
      rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (d.den : Int),
          ← Int.mul_assoc (a.den : Int) (d.den : Int),
          Int.mul_comm (a.den : Int) (d.den : Int),
          Int.mul_assoc (d.den : Int) (a.den : Int), ← Int.mul_assoc b.num (d.den : Int)]
    rw [hL, hR] at hmul
    exact hmul
  have h2 : (c.num * (a.den : Int)) * ((b.den : Int) * (d.den : Int)) ≤
      (d.num * (b.den : Int)) * ((a.den : Int) * (c.den : Int)) := by
    have hmul := Int.mul_le_mul_of_nonneg_right hcd
      (Int.mul_nonneg (Int.le_of_lt (den_pos_int a)) (Int.le_of_lt (den_pos_int b)))
    have hL : (c.num * (d.den : Int)) * ((a.den : Int) * (b.den : Int)) =
        (c.num * (a.den : Int)) * ((b.den : Int) * (d.den : Int)) := by
      rw [Int.mul_assoc, ← Int.mul_assoc (d.den : Int) (a.den : Int),
          Int.mul_comm (d.den : Int) (a.den : Int),
          Int.mul_assoc (a.den : Int) (d.den : Int),
          Int.mul_comm (d.den : Int) (b.den : Int), ← Int.mul_assoc c.num (a.den : Int)]
    have hR : (d.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int)) =
        (d.num * (b.den : Int)) * ((a.den : Int) * (c.den : Int)) := by
      rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (b.den : Int),
          ← Int.mul_assoc (c.den : Int) (b.den : Int),
          Int.mul_comm (c.den : Int) (b.den : Int),
          Int.mul_assoc (b.den : Int) (c.den : Int),
          Int.mul_comm (c.den : Int) (a.den : Int), ← Int.mul_assoc d.num (b.den : Int)]
    rw [hL, hR] at hmul
    exact hmul
  exact Int.add_le_add h1 h2

theorem invNat_nonneg (k : Nat) (hk : 0 < k) : le zero (invNat k hk) := by
  unfold le zero invNat
  dsimp
  omega

theorem invNat_pos_le {k1 k2 : Nat} (h1 : 0 < k1) (h2 : 0 < k2) (hle : k1 ≤ k2) :
    le (invNat k2 h2) (invNat k1 h1) := by
  unfold le invNat
  dsimp
  omega

/-- Partial-fraction identity: `d * (1 / (k * (k + d))) == 1 / k - 1 / (k + d)`. -/
theorem partial_fraction (k d : Nat) (hk : 0 < k) (hd : 0 < d) :
    eq (mul (ofNat d) (invNat (k * (k + d)) (Nat.mul_pos hk (by omega))))
       (sub (invNat k hk) (invNat (k + d) (by omega))) := by
  unfold eq mul ofNat invNat sub add neg
  dsimp
  simp only [Int.one_mul, Int.mul_one, Int.neg_mul]
  have hL : (d : Int) * ((k : Int) * ((k : Int) + (d : Int))) =
      ((k : Int) + (d : Int) + -(k : Int)) * ((k : Int) * ((k : Int) + (d : Int))) := by
    have : (k : Int) + (d : Int) + -(k : Int) = (d : Int) := by omega
    rw [this]
  exact hL

end Q

/-- Simple decidable primality test (zero imports). -/
def hasDivisorFrom (n d fuel : Nat) : Bool :=
  match fuel with
  | 0 => false
  | f + 1 =>
    if d * d > n then false
    else if n % d == 0 then true
    else hasDivisorFrom n (d + 1) f

def isPrimeB (n : Nat) : Bool :=
  if n < 2 then false else !hasDivisorFrom n 2 n

/-- Harmonic number `H m = sum_{k = 1}^{m} 1 / k`. -/
def harmonic : Nat → Q
  | 0 => Q.zero
  | m + 1 => Q.add (harmonic m) (Q.invNat (m + 1) (by omega))

/-- Erdos #950 function `f(n) = sum_{p < n, p prime} 1 / (n - p)`. -/
def erdos950Aux (n : Nat) : Nat → Q
  | 0 => Q.zero
  | p + 1 =>
    let rest := erdos950Aux n p
    if h : isPrimeB p && p < n then
      have hp_lt : p < n := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).2
      Q.add rest (Q.invNat (n - p) (by omega))
    else rest

def f (n : Nat) : Q := erdos950Aux n n

/-- Unfiltered sum `sum_{p < t, p < n} 1 / (n - p)`. -/
def invShiftSum (n : Nat) : Nat → Q
  | 0 => Q.zero
  | p + 1 =>
    let rest := invShiftSum n p
    if h : p < n then Q.add rest (Q.invNat (n - p) (by omega)) else rest

/-- `sum_{k = 1}^{m} 1 / (a + k) == H (a + m) - H a`, expressed additively as
`H a + sum_{k = 1}^{m} 1 / (a + k) == H (a + m)`. -/
private theorem invShiftSum_eq_harmonic_diff (n : Nat) :
    ∀ k : Nat, k ≤ n →
    Q.eq (Q.add (harmonic (n - k)) (invShiftSum n k)) (harmonic n) := by
  intro k hk
  induction k with
  | zero =>
    simp only [invShiftSum, Nat.sub_zero]
    exact Q.add_zero (harmonic n)
  | succ k ih =>
    have hkn : k < n := by omega
    have hinv : invShiftSum n (k + 1) = Q.add (invShiftSum n k) (Q.invNat (n - k) (by omega)) := by
      simp [invShiftSum, hkn]
    rw [hinv]
    have hidx : n - k = (n - (k + 1)) + 1 := by omega
    have hharm : Q.eq (harmonic (n - k))
        (Q.add (harmonic (n - (k + 1))) (Q.invNat (n - k) (by omega))) := by
      have heq_h : harmonic (n - k) = harmonic ((n - (k + 1)) + 1) := congrArg harmonic hidx
      rw [heq_h]
      simp only [harmonic]
      have hinv_eq : Q.eq (Q.invNat (n - (k + 1) + 1) (by omega))
          (Q.invNat (n - k) (by omega)) := by
        unfold Q.eq Q.invNat; dsimp; omega
      exact Q.add_congr (Q.eq_refl _) hinv_eq
    have hrearr : Q.eq
        (Q.add (harmonic (n - (k + 1))) (Q.add (invShiftSum n k) (Q.invNat (n - k) (by omega))))
        (Q.add (Q.add (harmonic (n - (k + 1))) (Q.invNat (n - k) (by omega))) (invShiftSum n k)) := by
      refine Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.add_comm _ _)) ?_
      exact Q.eq_symm (Q.add_assoc _ _ _)
    refine Q.eq_trans hrearr ?_
    refine Q.eq_trans (Q.add_congr (Q.eq_symm hharm) (Q.eq_refl _)) ?_
    exact ih (by omega)

/-- `invShiftSum n n == harmonic n`. -/
theorem invShiftSum_self_eq_harmonic (n : Nat) : Q.eq (invShiftSum n n) (harmonic n) := by
  have h := invShiftSum_eq_harmonic_diff n n (Nat.le_refl n)
  simp only [Nat.sub_self, harmonic] at h
  exact Q.eq_trans (Q.eq_symm (Q.zero_add _)) h

/-- `erdos950Aux n t <= invShiftSum n t` for all `t`. -/
private theorem erdos950Aux_le_invShiftSum (n : Nat) :
    ∀ t : Nat, Q.le (erdos950Aux n t) (invShiftSum n t) := by
  intro t
  induction t with
  | zero => exact Q.le_refl _
  | succ t ih =>
    simp only [erdos950Aux, invShiftSum]
    by_cases htn : t < n
    · simp only [htn, decide_true, Bool.and_true, ↓reduceDIte]
      by_cases hp : isPrimeB t = true
      · simp only [hp]
        exact Q.add_le_add ih (Q.le_refl _)
      · simp only [hp]
        exact Q.le_trans (Q.le_of_eq (Q.eq_symm (Q.add_zero _)))
          (Q.add_le_add ih (Q.invNat_nonneg _ _))
    · simp only [htn, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceDIte]
      exact ih

/-- Upper bound: `f n <= H n` for all `n`. -/
theorem f_le_harmonic (n : Nat) : Q.le (f n) (harmonic n) :=
  Q.le_trans (erdos950Aux_le_invShiftSum n n) (Q.le_of_eq (invShiftSum_self_eq_harmonic n))

/-- Exact first-moment sum `sum_{n = 0}^{x - 1} f(n)`. -/
def firstMoment : Nat → Q
  | 0 => Q.zero
  | x + 1 => Q.add (firstMoment x) (f x)

/-- Exact RHS of the first moment identity: `sum_{p < x, p prime} H (x - 1 - p)`. -/
def primeHarmonicSumAux (x : Nat) : Nat → Q
  | 0 => Q.zero
  | p + 1 =>
    let rest := primeHarmonicSumAux x p
    if isPrimeB p && p < x then Q.add rest (harmonic (x - 1 - p)) else rest

def primeHarmonicSum (x : Nat) : Q := primeHarmonicSumAux x x

/-- Step lemma: `primeHarmonicSumAux (x + 1) t == primeHarmonicSumAux x t + erdos950Aux x t`
for all `t <= x`. -/
private theorem primeHarmonicSumAux_succ (x : Nat) :
    ∀ t : Nat, t ≤ x →
    Q.eq (primeHarmonicSumAux (x + 1) t)
         (Q.add (primeHarmonicSumAux x t) (erdos950Aux x t)) := by
  intro t htx
  induction t with
  | zero =>
    simp only [primeHarmonicSumAux, erdos950Aux]
    exact Q.eq_symm (Q.add_zero Q.zero)
  | succ t ih =>
    have hlt_x : t < x := by omega
    have hlt_x1 : t < x + 1 := by omega
    have hprev := ih (by omega)
    simp only [primeHarmonicSumAux, erdos950Aux]
    by_cases hp : isPrimeB t = true
    · have hc1 : (isPrimeB t && decide (t < x + 1)) = true := by simp [hp, hlt_x1]
      have hc0 : (isPrimeB t && decide (t < x)) = true := by simp [hp, hlt_x]
      simp only [hc1, hc0, ↓reduceIte, ↓reduceDIte]
      have hidx1 : x + 1 - 1 - t = (x - 1 - t) + 1 := by omega
      have hidx2 : (x - 1 - t) + 1 = x - t := by omega
      have hterm : Q.eq (harmonic (x + 1 - 1 - t))
          (Q.add (harmonic (x - 1 - t)) (Q.invNat (x - t) (by omega))) := by
        rw [hidx1]
        simp only [harmonic]
        have heq_inv : Q.eq (Q.invNat ((x - 1 - t) + 1) (by omega))
            (Q.invNat (x - t) (by omega)) := by
          unfold Q.eq Q.invNat; dsimp; omega
        exact Q.add_congr (Q.eq_refl _) heq_inv
      have hsum := Q.add_congr hprev hterm
      refine Q.eq_trans hsum ?_
      -- (A + B) + (C + D) == (A + C) + (B + D)
      refine Q.eq_trans (Q.add_assoc _ _ _) ?_
      refine Q.eq_trans (Q.add_congr (Q.eq_refl _)
        (Q.eq_trans (Q.eq_symm (Q.add_assoc _ _ _))
          (Q.eq_trans (Q.add_congr (Q.add_comm _ _) (Q.eq_refl _))
            (Q.add_assoc _ _ _)))) ?_
      exact Q.eq_symm (Q.add_assoc _ _ _)
    · have hc1 : (isPrimeB t && decide (t < x + 1)) = false := by simp [hp]
      have hc0 : (isPrimeB t && decide (t < x)) = false := by simp [hp]
      simp only [hc1, hc0, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
      exact hprev

/-- Exact first-moment identity for Erdos #950:
`sum_{n < x} f(n) == sum_{p < x, p prime} H (x - 1 - p)` for all `x`. -/
theorem erdos950_first_moment (x : Nat) :
    Q.eq (firstMoment x) (primeHarmonicSum x) := by
  induction x with
  | zero => exact Q.eq_refl Q.zero
  | succ x ih =>
    simp only [firstMoment, primeHarmonicSum, primeHarmonicSumAux]
    have htop : Q.eq (primeHarmonicSumAux (x + 1) (x + 1)) (primeHarmonicSumAux (x + 1) x) := by
      simp only [primeHarmonicSumAux]
      by_cases hp : isPrimeB x = true
      · have hc : (isPrimeB x && decide (x < x + 1)) = true := by simp [hp]
        simp only [hc, ↓reduceIte, show x + 1 - 1 - x = 0 by omega, harmonic]
        exact Q.add_zero _
      · have hc : (isPrimeB x && decide (x < x + 1)) = false := by simp [hp]
        simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact Q.eq_refl _
    exact Q.eq_trans (Q.add_congr ih (Q.eq_refl (f x)))
      (Q.eq_trans (Q.eq_symm (primeHarmonicSumAux_succ x x (Nat.le_refl x)))
        (Q.eq_symm htop))

/-- Lower bound: if `p` is prime and `p < t <= n`, then `1 / (n - p) <= erdos950Aux n t`. -/
private theorem inv_gap_le_erdos950Aux (n p : Nat) (hp : isPrimeB p = true) (hpn : p < n) :
    ∀ t : Nat, p < t → t ≤ n →
    Q.le (Q.invNat (n - p) (by omega)) (erdos950Aux n t) := by
  intro t hpt htn
  induction t with
  | zero => omega
  | succ t ih =>
    simp only [erdos950Aux]
    by_cases heq : p = t
    · subst heq
      have hcond : (isPrimeB p && decide (p < n)) = true := by
        simp [hp, show p < n by omega]
      simp only [hcond, ↓reduceDIte]
      have hnn : ∀ u : Nat, Q.le Q.zero (erdos950Aux n u) := by
        intro u
        induction u with
        | zero => exact Q.le_refl _
        | succ u ihu =>
          simp only [erdos950Aux]
          split
          · exact Q.le_trans (Q.le_of_eq (Q.eq_symm (Q.add_zero Q.zero)))
              (Q.add_le_add ihu (Q.invNat_nonneg _ _))
          · exact ihu
      exact Q.le_trans (Q.le_of_eq (Q.eq_symm (Q.zero_add _)))
        (Q.add_le_add (hnn p) (Q.le_refl _))
    · have hprev := ih (by omega) (by omega)
      split
      · exact Q.le_trans (Q.le_of_eq (Q.eq_symm (Q.add_zero _)))
          (Q.add_le_add hprev (Q.invNat_nonneg _ _))
      · exact hprev

/-- For every prime `p < n`, `1 / (n - p) <= f n`. -/
theorem f_ge_inv_gap {n p : Nat} (hp : isPrimeB p = true) (hpn : p < n) :
    Q.le (Q.invNat (n - p) (by omega)) (f n) :=
  inv_gap_le_erdos950Aux n p hp hpn n hpn (Nat.le_refl n)

/-- For every prime `p`, `1 <= f (p + 1)`. -/
theorem f_succ_prime_ge_one {p : Nat} (hp : isPrimeB p = true) :
    Q.le Q.one (f (p + 1)) := by
  have h := f_ge_inv_gap (n := p + 1) hp (by omega)
  have h1 : Q.eq Q.one (Q.invNat ((p + 1) - p) (by omega)) := by
    unfold Q.eq Q.one Q.invNat; dsimp; omega
  exact Q.le_trans (Q.le_of_eq h1) h

/-- Partial-fraction telescoping sum `sum_{k=1}^{M} 1 / (k * (k + d))`. -/
def pairSum (d : Nat) (hd : 0 < d) : Nat → Q
  | 0 => Q.zero
  | m + 1 =>
    Q.add (pairSum d hd m) (Q.invNat ((m + 1) * (m + 1 + d)) (Nat.mul_pos (by omega) (by omega)))

/-- Exact telescoping identity: for all `d >= 1` and `M >= 0`,
`d * sum_{k=1}^{M} 1 / (k * (k + d)) + H (M + d) == H M + H d`. -/
theorem pair_telescoping (d : Nat) (hd : 0 < d) :
    ∀ M : Nat,
    Q.eq (Q.add (Q.mul (Q.ofNat d) (pairSum d hd M)) (harmonic (M + d)))
         (Q.add (harmonic M) (harmonic d)) := by
  intro M
  induction M with
  | zero =>
    simp only [pairSum, harmonic, Nat.zero_add]
    have hm0 : Q.eq (Q.mul (Q.ofNat d) Q.zero) Q.zero := by
      unfold Q.eq Q.mul Q.ofNat Q.zero
      dsimp
      omega
    exact Q.eq_trans (Q.add_congr hm0 (Q.eq_refl _))
      (Q.eq_trans (Q.zero_add _) (Q.eq_symm (Q.zero_add _)))
  | succ m ih =>
    -- Inductive step uses `Q.partial_fraction (m + 1) d`:
    -- d * (1 / ((m+1)*(m+1+d))) + 1/(m+1+d) == 1/(m+1).
    have hstep_pf : Q.eq
        (Q.add (Q.mul (Q.ofNat d)
                 (Q.invNat ((m + 1) * (m + 1 + d)) (Nat.mul_pos (by omega) (by omega))))
               (Q.invNat (m + 1 + d) (by omega)))
        (Q.invNat (m + 1) (by omega)) := by
      unfold Q.eq Q.add Q.mul Q.ofNat Q.invNat
      dsimp
      simp only [Int.one_mul, Int.mul_one]
      have h1 : (d : Int) * ((m : Int) + 1 + (d : Int)) +
          ((m : Int) + 1) * ((m : Int) + 1 + (d : Int)) =
          ((m : Int) + 1 + (d : Int)) * ((m : Int) + 1 + (d : Int)) := by
        rw [← Int.add_mul, Int.add_comm (d : Int) ((m : Int) + 1)]
      have h2 : (((m : Int) + 1) * ((m : Int) + 1 + (d : Int))) * ((m : Int) + 1 + (d : Int)) =
          ((m : Int) + 1) * (((m : Int) + 1 + (d : Int)) * ((m : Int) + 1 + (d : Int))) :=
        Int.mul_assoc _ _ _
      rw [h1, h2]
      exact Int.mul_comm _ _
    have hmul_add : ∀ a b : Q,
        Q.eq (Q.mul (Q.ofNat d) (Q.add a b))
             (Q.add (Q.mul (Q.ofNat d) a) (Q.mul (Q.ofNat d) b)) := by
      intro a b
      unfold Q.eq Q.mul Q.ofNat Q.add
      dsimp
      simp only [Int.one_mul]
      rw [Int.mul_add, Int.mul_assoc (d : Int) a.num _, Int.mul_assoc (d : Int) b.num _]
    have hrearr : Q.eq
        (Q.add (Q.mul (Q.ofNat d) (pairSum d hd (m + 1))) (harmonic (m + 1 + d)))
        (Q.add (Q.add (Q.mul (Q.ofNat d) (pairSum d hd m)) (harmonic (m + d)))
               (Q.add (Q.mul (Q.ofNat d)
                        (Q.invNat ((m + 1) * (m + 1 + d)) (Nat.mul_pos (by omega) (by omega))))
                      (Q.invNat (m + 1 + d) (by omega)))) := by
      have hidx : m + 1 + d = (m + d) + 1 := by omega
      have h1 : Q.eq (harmonic (m + 1 + d))
          (Q.add (harmonic (m + d)) (Q.invNat (m + 1 + d) (by omega))) := by
        have heq_h : harmonic (m + 1 + d) = harmonic ((m + d) + 1) := congrArg harmonic hidx
        rw [heq_h]
        simp only [harmonic]
        have hinv_eq : Q.eq (Q.invNat (m + d + 1) (by omega))
            (Q.invNat (m + 1 + d) (by omega)) := by
          unfold Q.eq Q.invNat; dsimp; omega
        exact Q.add_congr (Q.eq_refl _) hinv_eq
      have h2 := Q.add_congr
        (hmul_add (pairSum d hd m)
          (Q.invNat ((m + 1) * (m + 1 + d)) (Nat.mul_pos (by omega) (by omega))))
        h1
      refine Q.eq_trans h2 ?_
      -- (A + B) + (C + D) == (A + C) + (B + D)
      have swap4 : ∀ A B C D : Q,
          Q.eq (Q.add (Q.add A B) (Q.add C D)) (Q.add (Q.add A C) (Q.add B D)) := by
        intro A B C D
        refine Q.eq_trans (Q.add_assoc A B (Q.add C D)) ?_
        refine Q.eq_trans (Q.add_congr (Q.eq_refl A)
          (Q.eq_trans (Q.eq_symm (Q.add_assoc B C D))
            (Q.eq_trans (Q.add_congr (Q.add_comm B C) (Q.eq_refl D))
              (Q.add_assoc C B D)))) ?_
        exact Q.eq_symm (Q.add_assoc A C (Q.add B D))
      exact swap4 _ _ _ _
    refine Q.eq_trans hrearr ?_
    refine Q.eq_trans (Q.add_congr ih hstep_pf) ?_
    -- (H m + H d) + 1/(m+1) == (H m + 1/(m+1)) + H d
    refine Q.eq_trans (Q.add_assoc (harmonic m) (harmonic d) (Q.invNat (m + 1) (by omega))) ?_
    refine Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.add_comm (harmonic d) _)) ?_
    exact Q.eq_symm (Q.add_assoc (harmonic m) _ (harmonic d))

/-- Small exact values of Erdos #950's function `f(n)`:
`f 3 == 1`, `f 4 == 3/2`, `f 5 == 5/6 < 1`, `f 6 == 19/12`, `f 7 == 19/20`,
`f 8 == 17/10`. -/
theorem erdos950_f_small :
    Q.eq (f 3) Q.one ∧
    Q.eq (f 4) ⟨3, 2, by omega⟩ ∧
    Q.eq (f 5) ⟨5, 6, by omega⟩ ∧
    Q.lt (f 5) Q.one ∧
    Q.eq (f 6) ⟨19, 12, by omega⟩ ∧
    Q.eq (f 7) ⟨19, 20, by omega⟩ ∧
    Q.eq (f 8) ⟨17, 10, by omega⟩ := by
  unfold Q.eq Q.lt
  decide
