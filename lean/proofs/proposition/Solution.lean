import Target
import Mathlib.Data.Nat.Choose.Lucas

open PowerSeries

-- Factoring the inner series leaves an ordinary binomial coefficient.
private theorem innerCoeff (k d : ℕ) :
    coeff d (((X : PowerSeries ℚ) ^ 2 + X ^ 3) ^ k) =
      if 2 * k ≤ d then (k.choose (d - 2 * k) : ℚ) else 0 := by
  have h : (X : PowerSeries ℚ) ^ 2 + X ^ 3 = X ^ 2 * (1 + X) := by ring
  rw [h, mul_pow, ← pow_mul, coeff_X_pow_mul']
  have binomial (j : ℕ) : coeff j ((1 + (X : PowerSeries ℚ)) ^ k) = (k.choose j : ℚ) := by
    simpa only [← Polynomial.coeff_coe, Polynomial.coe_add, Polynomial.coe_one,
      Polynomial.coe_X, Polynomial.coe_pow] using Polynomial.coeff_one_add_X_pow ℚ k j
  rw [binomial]

private theorem compCoeff (f : PowerSeries ℚ) (d : ℕ) :
    coeff d (comp f (X ^ 2 + X ^ 3)) =
      ∑ k ∈ Finset.range (d / 2 + 1), coeff k f * (k.choose (d - 2 * k) : ℚ) := by
  rw [comp, coeff_mk]
  rw [← Finset.sum_subset (Finset.range_mono (by omega :
    d / 2 + 1 ≤ d + 1))]
  · apply Finset.sum_congr rfl
    intro k hk
    have h := Finset.mem_range.mp hk
    rw [innerCoeff, ite_eq_left (by omega)]
  · intro k _ hk
    simp only [Finset.mem_range, not_lt] at hk
    rw [innerCoeff, ite_eq_right (by omega), mul_zero]

private theorem recurrence (f : PowerSeries ℚ) (h : EqC f) (m : ℕ) (hm : 0 < m) :
    coeff m f = ∑ k ∈ Finset.range ((m + 2) / 2 + 1),
      coeff k f * (k.choose (m + 2 - 2 * k) : ℚ) := by
  have hcoeff := congrArg (coeff (m + 2)) h
  change coeff (m + 2) (comp f (X ^ 2 + X ^ 3)) = coeff (m + 2) (X ^ 2 * (1 + f)) at hcoeff
  rw [compCoeff, coeff_X_pow_mul, map_add, coeff_one, ite_eq_right hm.ne', zero_add] at hcoeff
  exact hcoeff.symm

private def seededCoeff : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | m + 3 =>
    ∑ k ∈ Finset.range ((m + 5) / 2 + 1),
      if _h : k < m + 3 then seededCoeff k * (k.choose (m + 5 - 2 * k) : ℤ) else 0
termination_by n => n
decreasing_by omega

private theorem seededCoeff_rec (m : ℕ) (hm : 3 ≤ m) :
    seededCoeff m = ∑ k ∈ Finset.range ((m + 2) / 2 + 1),
      seededCoeff k * (k.choose (m + 2 - 2 * k) : ℤ) := by
  obtain ⟨a, rfl⟩ : ∃ a, m = a + 3 := ⟨m - 3, by omega⟩
  rw [seededCoeff]
  apply Finset.sum_congr rfl
  intro k hk
  have h := Finset.mem_range.mp hk
  rw [dite_eq_left (by omega)]

private noncomputable def seededSeries : PowerSeries ℚ := PowerSeries.mk fun m => (seededCoeff m : ℚ)

@[simp] private theorem seededSeriesCoeff (m : ℕ) :
    coeff m seededSeries = (seededCoeff m : ℚ) := coeff_mk _ _

private theorem seededSeries_seeds : Seeded seededSeries := by
  simp [Seeded, seededCoeff]

private theorem seededSeries_eq : EqC seededSeries := by
  unfold EqC
  ext d
  rw [compCoeff, coeff_X_pow_mul', map_add]
  by_cases hd : 5 ≤ d
  · have hd' : 2 ≤ d := by omega
    have hdz : d - 2 ≠ 0 := by omega
    rw [ite_eq_left hd', coeff_one, ite_eq_right hdz, zero_add, seededSeriesCoeff]
    have hr := seededCoeff_rec (d - 2) (by omega)
    have hs : d - 2 + 2 = d := by omega
    rw [hs] at hr
    simp only [seededSeriesCoeff]
    exact_mod_cast hr.symm
  · interval_cases d <;> norm_num [Finset.sum_range_succ, seededCoeff]

private theorem seededUnique (f : PowerSeries ℚ) (hs : Seeded f) (he : EqC f) :
    f = seededSeries := by
  ext m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : 3 ≤ m
    · rw [recurrence f he m (by omega), recurrence seededSeries seededSeries_eq m (by omega)]
      apply Finset.sum_congr rfl
      intro k hk
      have h := Finset.mem_range.mp hk
      rw [ih k (by omega)]
    · interval_cases m <;> simp [seededCoeff, hs.1, hs.2.1, hs.2.2]

private theorem dvdChooseLowDigit {p k j : ℕ} [Fact p.Prime] (h : k % p < j % p) :
    (p : ℤ) ∣ (k.choose j : ℤ) := by
  have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := k) (k := j)
  rw [Nat.choose_eq_zero_of_lt h, zero_mul, Nat.modEq_zero_iff_dvd] at hl
  exact_mod_cast hl

private theorem seededCoeff_even (m : ℕ) (hm : 3 ≤ m) (ho : m % 2 = 1) :
    (2 : ℤ) ∣ seededCoeff m := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rw [seededCoeff_rec m hm]
    apply Finset.dvd_sum
    intro k hk
    have bound := Finset.mem_range.mp hk
    by_cases he : k % 2 = 0
    · apply dvd_mul_of_dvd_right
      exact dvdChooseLowDigit (p := 2) (by omega)
    · by_cases hsmall : k < 3
      · have hz : k.choose (m + 2 - 2 * k) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hz]
      · exact dvd_mul_of_dvd_left (ih k (by omega) (by omega) (by omega)) _

private theorem seededCoeff_three (m : ℕ) (hm : 5 ≤ m) (hr : m % 3 = 2) :
    (3 : ℤ) ∣ seededCoeff m := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rw [seededCoeff_rec m (by omega)]
    apply Finset.dvd_sum
    intro k hk
    have bound := Finset.mem_range.mp hk
    by_cases he : k % 3 = 2
    · by_cases hsmall : k < 5
      · have hz : k.choose (m + 2 - 2 * k) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hz]
      · exact dvd_mul_of_dvd_left (ih k (by omega) (by omega) he) _
    · apply dvd_mul_of_dvd_right
      exact dvdChooseLowDigit (p := 3) (by omega)

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨⟨seededSeries, ⟨seededSeries_seeds, seededSeries_eq⟩, ?_⟩, ?_⟩
  · rintro f ⟨hs, he⟩
    exact seededUnique f hs he
  · intro f hs he
    rw [seededUnique f hs he]
    refine ⟨fun m => ⟨seededCoeff m, seededSeriesCoeff m⟩, ?_⟩
    intro n hn
    obtain ⟨a, ha⟩ := seededCoeff_even (2 * n - 1) (by omega) (by omega)
    obtain ⟨b, hb⟩ := seededCoeff_three (3 * n - 1) (by omega) (by omega)
    exact ⟨⟨a, by rw [seededSeriesCoeff, ha]; push_cast; rfl⟩,
           ⟨b, by rw [seededSeriesCoeff, hb]; push_cast; rfl⟩⟩
