import Mathlib
import Theorems.DunfordSchwartz.A
import Theorems.DunfordSchwartz.B

/-!
# Dunford–Schwartz: A ↔ B (Euler)

Both directions unfold the hypotheses on one side and rebuild the hypotheses on the other
(norm ↔ integral of norm, `eLpNorm … ∞` ↔ a.e. bounds, `T ^ k` ↔ `(⇑T)^[k]`, convergence ↔
Cauchy in `ℂ`, canonical representative ↔ arbitrary representatives). Neither side's theorem is
proved. `B.Statement` is universe polymorphic; `A` quantifies over `Type`, so we compare at `u = 0`.
-/

namespace TuriMath.DunfordSchwartz

open MeasureTheory Filter Topology
open scoped ENNReal

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X}

lemma norm_iff_integral (T : (X →₁[μ] ℂ) →ₗ[ℂ] (X →₁[μ] ℂ)) :
    (∀ f : X →₁[μ] ℂ, ‖T f‖ ≤ ‖f‖) ↔ (∀ f : Lp ℂ 1 μ, ∫ x, ‖T f x‖ ∂μ ≤ ∫ x, ‖f x‖ ∂μ) := by
  simp only [L1.norm_eq_integral_norm]

lemma sup_iff (T : (X →₁[μ] ℂ) →ₗ[ℂ] (X →₁[μ] ℂ)) :
    (∀ f : X →₁[μ] ℂ, eLpNorm (T f) ∞ μ ≤ eLpNorm f ∞ μ) ↔
    (∀ (f : Lp ℂ 1 μ) (C : ℝ), (∀ᵐ x ∂μ, ‖f x‖ ≤ C) → ∀ᵐ x ∂μ, ‖T f x‖ ≤ C) := by
  constructor
  · intro h f C hC
    by_cases hneg : C < 0
    · filter_upwards [hC] with x hx
      linarith [norm_nonneg (f x)]
    · have hC0 : 0 ≤ C := not_lt.mp hneg
      have h1 : eLpNorm f ∞ μ ≤ ENNReal.ofReal C := by
        rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
        refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
        filter_upwards [hC] with x hx
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal hx
      have h2 := (h f).trans h1
      rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable (T f))] at h2
      filter_upwards [ae_le_eLpNormEssSup (f := ⇑(T f)) (μ := μ)] with x hx
      have := hx.trans h2
      rw [← ofReal_norm] at this
      exact (ENNReal.ofReal_le_ofReal_iff hC0).mp this
  · intro h f
    by_cases htop : eLpNorm f ∞ μ = ⊤
    · rw [htop]; exact le_top
    · have hC := h f (eLpNorm f ∞ μ).toReal (by
        have hf := eLpNorm_exponent_top (Lp.aestronglyMeasurable f) (μ := μ)
        filter_upwards [ae_le_eLpNormEssSup (f := ⇑f) (μ := μ)] with x hx
        rw [← ofReal_norm, ← hf] at hx
        have := ENNReal.toReal_mono htop hx
        simpa [ENNReal.toReal_ofReal (norm_nonneg _)] using this)
      rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable (T f))]
      refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
      filter_upwards [hC] with x hx
      rw [← ofReal_norm, ← ENNReal.ofReal_toReal htop]
      exact ENNReal.ofReal_le_ofReal hx

end

theorem equiv : A.Statement ↔ B.Statement.{0} := by
  constructor
  · intro hA X _ μ _ T h1 h2 f g hg
    have hA' := hA X μ T ((norm_iff_integral T).mpr h1) ((sup_iff T).mpr h2) f
    have hg' : ∀ᵐ x ∂μ, ∀ k, g k x = ((T ^ k) f : X →₁[μ] ℂ) x := by
      rw [ae_all_iff]
      intro k
      have := hg k
      rw [pow_apply_eq_iterate]
      exact this
    filter_upwards [hA', hg'] with x hx hgx
    obtain ⟨l, hl⟩ := hx
    have hc := hl.cauchySeq
    have : (fun n : ℕ => B.avg g n x) =
        fun n : ℕ => (n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, (T ^ k) f x := by
      funext n
      simp [B.avg, hgx, one_div]
    rw [← this] at hc
    intro ε hε
    simpa [dist_eq_norm] using Metric.cauchySeq_iff.mp hc ε hε
  · intro hB X _ μ _ T h1 h2 f
    have hB' := hB X μ T ((norm_iff_integral T).mp h1) ((sup_iff T).mp h2) f
      (fun k => ⇑((T ^ k) f : X →₁[μ] ℂ)) (fun k => by simp [pow_apply_eq_iterate])
    filter_upwards [hB'] with x hx
    have hc : CauchySeq (fun n : ℕ => (n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, (T ^ k) f x) := by
      refine Metric.cauchySeq_iff.mpr (fun ε hε => ?_)
      simpa [B.avg, one_div, dist_eq_norm] using hx ε hε
    exact cauchySeq_tendsto_of_complete hc

end TuriMath.DunfordSchwartz
