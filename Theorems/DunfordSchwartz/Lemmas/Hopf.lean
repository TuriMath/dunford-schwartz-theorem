import Mathlib

/-!
# Lemma DS2: Hopf's maximal ergodic lemma for positive L¹ contractions

Garsia's proof (A. Garsia, J. Math. Mech. 14 (1965)): uses only positivity and
`‖S f‖₁ ≤ ‖f‖₁`.  `S` is a positive linear operator on the real `L¹(X, μ)`.
With `u k = ∑_{j<k} S^j f` and `M_n = max_{1≤k≤n} u k`, we show `∫_{M_n > 0} f ≥ 0`, and the
same for `sup_n M_n > 0`.
-/

namespace TuriMath.DunfordSchwartz.Lemmas

open MeasureTheory Filter Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The partial sums `∑_{j<k} S^j f` in `L¹`. -/
noncomputable def partialSum (S : (X →₁[μ] ℝ) →ₗ[ℝ] (X →₁[μ] ℝ)) (f : X →₁[μ] ℝ) (k : ℕ) :
    X →₁[μ] ℝ := ∑ j ∈ Finset.range k, (S ^ j) f

/-- `max(0, u 1, …, u n)` in the lattice `L¹`. -/
noncomputable def posMax (S : (X →₁[μ] ℝ) →ₗ[ℝ] (X →₁[μ] ℝ)) (f : X →₁[μ] ℝ) :
    ℕ → X →₁[μ] ℝ
  | 0 => 0
  | n + 1 => posMax S f n ⊔ partialSum S f (n + 1)

lemma partialSum_succ (S : (X →₁[μ] ℝ) →ₗ[ℝ] (X →₁[μ] ℝ)) (f : X →₁[μ] ℝ) (k : ℕ) :
    partialSum S f (k + 1) = f + S (partialSum S f k) := by
  induction k with
  | zero => simp [partialSum]
  | succ k ih =>
    have : partialSum S f (k + 1 + 1) = partialSum S f (k + 1) + (S ^ (k + 1)) f := by
      simp [partialSum, Finset.sum_range_succ]
    have h2 : (S ^ (k + 1)) f = S ((S ^ k) f) := by rw [pow_succ', mul_apply_eq_comp]
    have h3 : partialSum S f (k + 1) = partialSum S f k + (S ^ k) f := by
      simp [partialSum, Finset.sum_range_succ]
    rw [this, h2]
    conv_rhs => rw [h3]
    rw [ih, map_add]; abel

lemma posMax_mono (S : (X →₁[μ] ℝ) →ₗ[ℝ] (X →₁[μ] ℝ)) (f : X →₁[μ] ℝ) :
    Monotone (posMax S f) :=
  monotone_nat_of_le_succ fun n => le_sup_left

lemma partialSum_le_posMax (S : (X →₁[μ] ℝ) →ₗ[ℝ] (X →₁[μ] ℝ)) (f : X →₁[μ] ℝ) (n : ℕ) :
    partialSum S f n ≤ posMax S f n := by
  cases n with
  | zero => simp [partialSum, posMax]
  | succ _ => exact le_sup_right

lemma posMax_nonneg (S : (X →₁[μ] ℝ) →ₗ[ℝ] (X →₁[μ] ℝ)) (f : X →₁[μ] ℝ) (n : ℕ) :
    0 ≤ posMax S f n :=
  (posMax_mono S f (Nat.zero_le n)).trans' (by simp [posMax])

/-- Positive operators are monotone. -/
lemma mono_of_pos {S : (X →₁[μ] ℝ) →ₗ[ℝ] (X →₁[μ] ℝ)} (hpos : ∀ g, 0 ≤ g → 0 ≤ S g)
    {g h : X →₁[μ] ℝ} (hgh : g ≤ h) : S g ≤ S h := by
  have := hpos (h - g) (sub_nonneg.mpr hgh)
  rwa [map_sub, sub_nonneg] at this

/-- Garsia's key inequality: `G_n ≤ (f + S G_n)⁺`. -/
lemma posMax_le (S : (X →₁[μ] ℝ) →ₗ[ℝ] (X →₁[μ] ℝ)) (hpos : ∀ g, 0 ≤ g → 0 ≤ S g)
    (f : X →₁[μ] ℝ) (n : ℕ) :
    posMax S f n ≤ (f + S (posMax S f n)) ⊔ 0 := by
  induction n with
  | zero => simp [posMax]
  | succ n ih =>
    have hm : S (posMax S f n) ≤ S (posMax S f (n + 1)) :=
      mono_of_pos hpos (posMax_mono S f (Nat.le_succ n))
    refine sup_le ?_ ?_
    · exact ih.trans (sup_le_sup_right (add_le_add le_rfl hm) 0)
    · refine le_trans ?_ le_sup_left
      rw [partialSum_succ]
      exact add_le_add le_rfl (mono_of_pos hpos (partialSum_le_posMax S f n) |>.trans hm)

/-- Core integral step. -/
lemma core (G f SG : X →₁[μ] ℝ) (hG0 : 0 ≤ G) (hS0 : 0 ≤ SG) (hnorm : ‖SG‖ ≤ ‖G‖)
    (hle : G ≤ (f + SG) ⊔ 0) :
    0 ≤ ∫ x in {x | 0 < G x}, f x ∂μ := by
  set A : Set X := {x | 0 < G x} with hA
  have hAm : NullMeasurableSet A μ :=
    nullMeasurableSet_lt aemeasurable_const (Lp.aestronglyMeasurable G).aemeasurable
  have hG0' : 0 ≤ᵐ[μ] G := (Lp.coeFn_nonneg G).mpr hG0
  have hS0' : 0 ≤ᵐ[μ] SG := (Lp.coeFn_nonneg SG).mpr hS0
  have hle' : ∀ᵐ x ∂μ, G x ≤ max (f x + SG x) 0 := by
    filter_upwards [(Lp.coeFn_le _ _).mpr hle, Lp.coeFn_sup (f + SG) 0, Lp.coeFn_add f SG,
      Lp.coeFn_zero ℝ 1 μ] with x h1 h2 h3 h4
    rw [h2] at h1
    simp only [Pi.sup_apply] at h1
    rw [h3, h4] at h1
    simpa using h1
  have hint : ∀ g : X →₁[μ] ℝ, Integrable g μ := fun g => L1.integrable_coeFn g
  -- pointwise on A
  have hpt : ∀ᵐ x ∂μ.restrict A, G x - SG x ≤ f x := by
    rw [ae_restrict_iff'₀ hAm]
    filter_upwards [hle'] with x hx hxA
    have : 0 < G x := hxA
    rcases le_total (f x + SG x) 0 with h | h
    · rw [max_eq_right h] at hx; linarith
    · rw [max_eq_left h] at hx; linarith
  have h1 : ∫ x in A, (G x - SG x) ∂μ ≤ ∫ x in A, f x ∂μ :=
    setIntegral_mono_ae_restrict (((hint G).sub (hint SG)).integrableOn) (hint f).integrableOn hpt
  have h2 : ∫ x in A, (G x - SG x) ∂μ = ∫ x in A, G x ∂μ - ∫ x in A, SG x ∂μ :=
    integral_sub (hint G).integrableOn (hint SG).integrableOn
  have h3 : ∫ x in A, G x ∂μ = ∫ x, G x ∂μ := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [hG0'] with x hx hxA
    exact le_antisymm (not_lt.mp hxA) hx
  have h4 : ∫ x in A, SG x ∂μ ≤ ∫ x, SG x ∂μ :=
    setIntegral_le_integral (hint SG) hS0'
  have hnG : ‖G‖ = ∫ x, G x ∂μ := by
    rw [L1.norm_eq_integral_norm]
    exact integral_congr_ae (by filter_upwards [hG0'] with x hx; simpa using hx)
  have hnS : ‖SG‖ = ∫ x, SG x ∂μ := by
    rw [L1.norm_eq_integral_norm]
    exact integral_congr_ae (by filter_upwards [hS0'] with x hx; simpa using hx)
  linarith

/-- **Hopf's maximal ergodic lemma** (finite horizon).  `M_n > 0` is expressed as
"some `u k` with `1 ≤ k ≤ n` is positive at `x`". -/
theorem hopf_maximal (S : (X →₁[μ] ℝ) →ₗ[ℝ] (X →₁[μ] ℝ)) (hpos : ∀ g, 0 ≤ g → 0 ≤ S g)
    (hcontr : ∀ g, ‖S g‖ ≤ ‖g‖) (f : X →₁[μ] ℝ) (n : ℕ) :
    0 ≤ ∫ x in {x | ∃ k, 1 ≤ k ∧ k ≤ n ∧ 0 < partialSum S f k x}, f x ∂μ := by
  have hcore := core (posMax S f n) f (S (posMax S f n)) (posMax_nonneg S f n)
    (hpos _ (posMax_nonneg S f n)) (hcontr _) (posMax_le S hpos f n)
  -- the sets agree a.e.
  have hae : ∀ᵐ x ∂μ, (0 < posMax S f n x ↔ ∃ k, 1 ≤ k ∧ k ≤ n ∧ 0 < partialSum S f k x) := by
    have key : ∀ m, ∀ᵐ x ∂μ, (0 < posMax S f m x ↔ ∃ k, 1 ≤ k ∧ k ≤ m ∧ 0 < partialSum S f k x) := by
      intro m
      induction m with
      | zero =>
        filter_upwards [Lp.coeFn_zero ℝ 1 μ] with x hx
        rw [show posMax S f 0 x = 0 from hx]
        simp
      | succ m ih =>
        filter_upwards [ih, Lp.coeFn_sup (posMax S f m) (partialSum S f (m + 1))] with x h1 h2
        have : posMax S f (m + 1) x = max (posMax S f m x) (partialSum S f (m + 1) x) := h2
        rw [this, lt_max_iff, h1]
        constructor
        · rintro (⟨k, hk1, hk2, hk3⟩ | h)
          · exact ⟨k, hk1, by omega, hk3⟩
          · exact ⟨m + 1, by omega, le_rfl, h⟩
        · rintro ⟨k, hk1, hk2, hk3⟩
          rcases Nat.lt_or_ge k (m + 1) with h | h
          · exact Or.inl ⟨k, hk1, by omega, hk3⟩
          · obtain rfl : k = m + 1 := by omega
            exact Or.inr hk3
    exact key n
  have hset : {x | 0 < posMax S f n x} =ᵐ[μ] {x | ∃ k, 1 ≤ k ∧ k ≤ n ∧ 0 < partialSum S f k x} := by
    filter_upwards [hae] with x hx
    exact hx
  rwa [setIntegral_congr_set hset] at hcore

/-- **Hopf's maximal ergodic lemma** (infinite horizon): `∫_{sup_n M_n > 0} f ≥ 0`. -/
theorem hopf_maximal_sup (S : (X →₁[μ] ℝ) →ₗ[ℝ] (X →₁[μ] ℝ)) (hpos : ∀ g, 0 ≤ g → 0 ≤ S g)
    (hcontr : ∀ g, ‖S g‖ ≤ ‖g‖) (f : X →₁[μ] ℝ) :
    0 ≤ ∫ x in {x | ∃ k, 1 ≤ k ∧ 0 < partialSum S f k x}, f x ∂μ := by
  let s : ℕ → Set X := fun n => {x | ∃ k, 1 ≤ k ∧ k ≤ n ∧ 0 < partialSum S f k x}
  have hsm : ∀ n, NullMeasurableSet (s n) μ := by
    intro n
    have : s n = ⋃ k ∈ Finset.Icc 1 n, {x | 0 < partialSum S f k x} := by
      ext x; simp [s, and_assoc]
    rw [this]
    exact NullMeasurableSet.biUnion (Finset.Icc 1 n).countable_toSet fun k _ =>
      nullMeasurableSet_lt aemeasurable_const (Lp.aestronglyMeasurable _).aemeasurable
  have hmono : Monotone s := fun m n hmn x ⟨k, h1, h2, h3⟩ => ⟨k, h1, h2.trans hmn, h3⟩
  have hU : (⋃ n, s n) = {x | ∃ k, 1 ≤ k ∧ 0 < partialSum S f k x} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, s]
    exact ⟨fun ⟨_, k, h1, _, h3⟩ => ⟨k, h1, h3⟩, fun ⟨k, h1, h3⟩ => ⟨k, k, h1, le_rfl, h3⟩⟩
  have ht := tendsto_setIntegral_of_monotone₀ (f := fun x => f x) hsm hmono
    (L1.integrable_coeFn f).integrableOn
  rw [hU] at ht
  exact ge_of_tendsto' ht fun n => hopf_maximal S hpos hcontr f n

end TuriMath.DunfordSchwartz.Lemmas
