import Mathlib
import Theorems.DunfordSchwartz.Lemmas.Hopf
import Theorems.DunfordSchwartz.Lemmas.L1Sup

/-!
# Lemma DS3: maximal inequality for averages of a positive `L¹`–`L^∞` contraction

Route (recorded on the PR): apply Hopf (DS2) to `f = g - λ 1_E` with `E` of finite measure,
use `S^j 1_E ≤ 1` (from the `L^∞` bound) to compare `∑_{j<k} S^j f` with `∑_{j<k} S^j g - λ k`,
then let `E` exhaust `X` along `spanningSets μ`.
-/

namespace TuriMath.DunfordSchwartz.Lemmas

open MeasureTheory Filter Topology
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

lemma eLpNorm_pow_le (S : (X →₁[μ] ℝ) →ₗ[ℝ] (X →₁[μ] ℝ))
    (hinf : ∀ g, eLpNorm (S g) ∞ μ ≤ eLpNorm g ∞ μ) (h : X →₁[μ] ℝ) (j : ℕ) :
    eLpNorm ((S ^ j) h) ∞ μ ≤ eLpNorm h ∞ μ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have : (S ^ (j + 1)) h = S ((S ^ j) h) := by rw [pow_succ', mul_apply_eq_comp]
    rw [this]; exact (hinf _).trans ih

lemma ae_le_one_of_eLpNorm_le {u : X →₁[μ] ℝ} (h : eLpNorm u ∞ μ ≤ 1) : ∀ᵐ x ∂μ, u x ≤ 1 := by
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable u)] at h
  filter_upwards [eNorm_ae_le_eLpNormEssSup u μ] with x hx
  have : ‖u x‖ₑ ≤ 1 := hx.trans h
  have h2 : ‖u x‖ ≤ 1 := by
    rw [← ofReal_norm] at this
    simpa using (ENNReal.ofReal_le_one.mp this)
  exact (le_abs_self _).trans (by simpa using h2)

theorem maximal_inequality [SigmaFinite μ] (S : (X →₁[μ] ℝ) →ₗ[ℝ] (X →₁[μ] ℝ))
    (hpos : ∀ g, 0 ≤ g → 0 ≤ S g) (hcontr : ∀ g, ‖S g‖ ≤ ‖g‖)
    (hinf : ∀ g, eLpNorm (S g) ∞ μ ≤ eLpNorm g ∞ μ)
    (g : X →₁[μ] ℝ) (hg : 0 ≤ g) {l : ℝ} (hl : 0 < l) :
    ENNReal.ofReal l *
      μ {x | ∃ n : ℕ, 1 ≤ n ∧ l < (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (S ^ k) g x} ≤
      ENNReal.ofReal ‖g‖ := by
  set B : Set X := {x | ∃ n : ℕ, 1 ≤ n ∧ l < (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (S ^ k) g x}
    with hB
  have hint : ∀ h : X →₁[μ] ℝ, Integrable h μ := fun h => L1.integrable_coeFn h
  -- finite-measure step
  have step : ∀ E : Set X, MeasurableSet E → μ E < ∞ →
      ENNReal.ofReal l * μ (B ∩ E) ≤ ENNReal.ofReal ‖g‖ := by
    intro E hE hEfin
    set oE : X →₁[μ] ℝ := indicatorConstLp 1 hE hEfin.ne (1 : ℝ) with hoE
    set f : X →₁[μ] ℝ := g - l • oE with hf
    have hoE_le : ∀ k, ∀ᵐ x ∂μ, partialSum S oE k x ≤ k := by
      intro k
      have hj : ∀ j, ∀ᵐ x ∂μ, (S ^ j) oE x ≤ 1 := by
        intro j
        refine ae_le_one_of_eLpNorm_le ((eLpNorm_pow_le S hinf oE j).trans ?_)
        rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
        refine (eLpNormEssSup_le_of_ae_bound (C := 1) ?_).trans (by simp)
        filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := hE) (hμs := hEfin.ne) (c := (1:ℝ))]
          with x hx
        rw [hoE, hx]
        by_cases hxE : x ∈ E <;> simp [hxE]
      have hs := Lp.coeFn_finsetSum (Finset.range k) (fun j => (S ^ j) oE)
      filter_upwards [(ae_all_iff.mpr hj), hs] with x h1 h2
      have : partialSum S oE k x = ∑ j ∈ Finset.range k, (S ^ j) oE x := by
        simp only [partialSum]; rw [h2, Finset.sum_apply]
      rw [this]
      calc ∑ j ∈ Finset.range k, (S ^ j) oE x ≤ ∑ j ∈ Finset.range k, (1:ℝ) :=
            Finset.sum_le_sum fun j _ => h1 j
        _ = k := by simp
    set F : Set X := {x | ∃ k, 1 ≤ k ∧ 0 < partialSum S f k x} with hF
    have hhopf := hopf_maximal_sup S hpos hcontr f
    have hpsf : ∀ k, partialSum S f k = partialSum S g k - l • partialSum S oE k := by
      intro k
      simp only [partialSum, hf, map_sub, map_smul, Finset.sum_sub_distrib, Finset.smul_sum]
    have hsub : ∀ᵐ x ∂μ, x ∈ B → x ∈ F := by
      have hall := ae_all_iff.mpr hoE_le
      have hgs : ∀ k, ∀ᵐ x ∂μ, partialSum S g k x = ∑ j ∈ Finset.range k, (S ^ j) g x := by
        intro k
        filter_upwards [Lp.coeFn_finsetSum (Finset.range k) (fun j => (S ^ j) g)] with x hx
        simp only [partialSum]; rw [hx, Finset.sum_apply]
      have hfs : ∀ k, ∀ᵐ x ∂μ, partialSum S f k x = partialSum S g k x - l * partialSum S oE k x := by
        intro k
        filter_upwards [Lp.coeFn_sub (partialSum S g k) (l • partialSum S oE k),
          Lp.coeFn_smul l (partialSum S oE k)] with x h1 h2
        rw [hpsf k, h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul]
      filter_upwards [hall, ae_all_iff.mpr hgs, ae_all_iff.mpr hfs] with x h1 h2 h3 hx
      obtain ⟨n, hn1, hn⟩ := hx
      refine ⟨n, hn1, ?_⟩
      have hnpos : (0:ℝ) < n := by exact_mod_cast hn1
      rw [h3 n, h2 n]
      have : l * n < ∑ j ∈ Finset.range n, (S ^ j) g x := by
        rw [inv_mul_eq_div, lt_div_iff₀ hnpos] at hn
        exact hn
      nlinarith [h1 n, hl]
    -- integral computation
    have hFm : NullMeasurableSet F μ := by
      have : F = ⋃ k ∈ Set.Ici 1, {x | 0 < partialSum S f k x} := by ext x; simp [hF]
      rw [this]
      exact NullMeasurableSet.biUnion (Set.to_countable _) fun k _ =>
        nullMeasurableSet_lt aemeasurable_const (Lp.aestronglyMeasurable _).aemeasurable
    have hfae : f =ᵐ[μ] fun x => g x - l * E.indicator (fun _ => (1:ℝ)) x := by
      filter_upwards [Lp.coeFn_sub g (l • oE), Lp.coeFn_smul l oE,
        indicatorConstLp_coeFn (p := 1) (hs := hE) (hμs := hEfin.ne) (c := (1:ℝ))]
        with x h1 h2 h3
      rw [hf, h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, hoE, h3]
    have hI1 : IntegrableOn (fun x => l * E.indicator (fun _ => (1:ℝ)) x) F μ :=
      ((integrable_indicator_iff hE).mpr (integrableOn_const hEfin.ne)).const_mul l |>.integrableOn
    have hcalc : 0 ≤ ∫ x in F, g x ∂μ - l * μ.real (F ∩ E) := by
      have h0 : 0 ≤ ∫ x in F, (g x - l * E.indicator (fun _ => (1:ℝ)) x) ∂μ := by
        have := setIntegral_congr_ae₀ (f := fun x => f x)
          (g := fun x => g x - l * E.indicator (fun _ => (1:ℝ)) x) hFm
          (by filter_upwards [hfae] with x hx _ using hx)
        rw [← this]
        exact hhopf
      rw [integral_sub (hint g).integrableOn hI1, integral_const_mul,
        setIntegral_indicator hE] at h0
      simpa using h0
    have hgF : ∫ x in F, g x ∂μ ≤ ‖g‖ := by
      rw [norm_eq_integral_of_nonneg hg]
      exact setIntegral_le_integral (hint g) ((Lp.coeFn_nonneg g).mpr hg)
    have hfin : μ (F ∩ E) ≠ ∞ := (measure_mono Set.inter_subset_right).trans_lt hEfin |>.ne
    have h5 : l * μ.real (F ∩ E) ≤ ‖g‖ := by linarith
    have h6 : μ (B ∩ E) ≤ μ (F ∩ E) := by
      refine measure_mono_ae ?_
      filter_upwards [hsub] with x hx hxB
      exact ⟨hx hxB.1, hxB.2⟩
    calc ENNReal.ofReal l * μ (B ∩ E) ≤ ENNReal.ofReal l * μ (F ∩ E) := by gcongr
      _ = ENNReal.ofReal (l * μ.real (F ∩ E)) := by
          rw [ENNReal.ofReal_mul hl.le, Measure.real, ENNReal.ofReal_toReal hfin]
      _ ≤ _ := ENNReal.ofReal_le_ofReal h5
  -- exhaustion
  have hU : B = ⋃ N, B ∩ spanningSets μ N := by
    rw [← Set.inter_iUnion, iUnion_spanningSets, Set.inter_univ]
  have hdir : Monotone fun N => B ∩ spanningSets μ N :=
    fun a b hab => Set.inter_subset_inter_right _ (monotone_spanningSets μ hab)
  rw [hU, hdir.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le fun N =>
    step _ (measurableSet_spanningSets μ N) (measure_spanningSets_lt_top μ N)

end TuriMath.DunfordSchwartz.Lemmas
