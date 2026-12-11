import Mathlib

open PowerSeries

-- Formal composition f(g) (note.tex, Sec. 1: composition is formal and every inner
-- series g satisfies g(0) = 0): [x^n] f(g) = Σ_{k ≤ n} [x^k]f · [x^n] g^k.
noncomputable def comp (f g : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => ∑ k ∈ Finset.range (n + 1), coeff k f * coeff n (g ^ k)

-- Equation (eq:C): C(x^2 + x^3) = x^2 (1 + C(x)).
def EqC (f : PowerSeries ℚ) : Prop := comp f (X ^ 2 + X ^ 3) = X ^ 2 * (1 + f)

-- Seeded normalization C(0) = 0, c_1 = c_2 = 1.
def Seeded (f : PowerSeries ℚ) : Prop := coeff 0 f = 0 ∧ coeff 1 f = 1 ∧ coeff 2 f = 1

-- Theorem thm:C.
def wishpool_target_prop : Prop :=
  (∃! f : PowerSeries ℚ, Seeded f ∧ EqC f) ∧
  ∀ f : PowerSeries ℚ, Seeded f → EqC f →
    (∀ n : ℕ, ∃ z : ℤ, coeff n f = (z : ℚ)) ∧
    (∀ n : ℕ, 1 < n →
      (∃ z : ℤ, coeff (2 * n - 1) f = 2 * (z : ℚ)) ∧
      (∃ z : ℤ, coeff (3 * n - 1) f = 3 * (z : ℚ)))
