import Mathlib

/-!
# Dunford–Schwartz theorem: statement A (Noether)

Source (Wikipedia, "Dunford–Schwartz theorem", §Statement; Dunford–Schwartz,
J. Rational Mech. Anal. 5 (1956) 129–178):
> Let T be a linear operator from L^1 to L^1 with ‖T‖_1 ≤ 1 and ‖T‖_∞ ≤ 1. Then
>
> lim_{n→∞} (1/n) ∑_{k=0}^{n−1} T^k f
>
> exists almost everywhere for all f ∈ L^1.

Scope (from the issue): an arbitrary σ-finite measure space `(X, μ)`, complex scalars,
`L¹ = L¹(X, μ; ℂ)`. `T` is not assumed positive, nor induced by a map `X → X`.
-/

namespace TuriMath.DunfordSchwartz.A

open MeasureTheory Filter Topology
open scoped ENNReal

/-- Dunford–Schwartz pointwise ergodic theorem.

* "L^1": `X →₁[μ] ℂ`, Mathlib's `L¹(X, μ; ℂ)` (a.e.-classes), for `X : Type` with a
  `MeasurableSpace` and a measure `μ` with `SigmaFinite μ` (scope choice in the issue).
* "linear operator from L^1 to L^1": `T : (X →₁[μ] ℂ) →ₗ[ℂ] (X →₁[μ] ℂ)`, ℂ-linear. Continuity
  is not assumed (it follows from the next hypothesis).
* "‖T‖_1 ≤ 1": `∀ f, ‖T f‖ ≤ ‖f‖`, with `‖·‖` the L¹ norm on `X →₁[μ] ℂ`.
* "‖T‖_∞ ≤ 1": `∀ f, eLpNorm (T f) ∞ μ ≤ eLpNorm f ∞ μ` (values in `ℝ≥0∞`). For `f ∉ L^∞` the
  right side is `∞` and the condition is vacuous, so this says exactly: `T` does not increase the
  essential sup norm of any `f ∈ L¹ ∩ L^∞`.
* "T^k": `T ^ k` in the monoid `Module.End ℂ (X →₁[μ] ℂ)`, so `T ^ 0 = id`.
* "(1/n) ∑_{k=0}^{n−1} T^k f" at a point `x`: `(n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, (T ^ k) f x`,
  where `(T ^ k) f x` uses Mathlib's chosen representative of the class `(T ^ k) f`. Any other
  choice of representatives differs only on a countable union of null sets, so the a.e.
  statement does not depend on it. (The `n = 0` term is `0`; irrelevant for the limit.)
* "lim_{n→∞} … exists": `∃ l : ℂ, Tendsto (…) atTop (𝓝 l)`.
* "almost everywhere": `∀ᵐ x ∂μ`.
* "for all f ∈ L^1": `∀ f : X →₁[μ] ℂ`.
-/
def Statement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (T : (X →₁[μ] ℂ) →ₗ[ℂ] (X →₁[μ] ℂ)),
    (∀ f : X →₁[μ] ℂ, ‖T f‖ ≤ ‖f‖) →
    (∀ f : X →₁[μ] ℂ, eLpNorm (T f) ∞ μ ≤ eLpNorm f ∞ μ) →
    ∀ f : X →₁[μ] ℂ, ∀ᵐ x ∂μ, ∃ l : ℂ,
      Tendsto (fun n : ℕ => (n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, (T ^ k) f x) atTop (𝓝 l)

/-! ## Sanity section: the hypotheses can all hold at once -/

/-- On Lebesgue measure on `ℝ` (σ-finite, not finite), the identity operator satisfies both
contraction hypotheses. -/
example :
    ∃ T : (ℝ →₁[(volume : Measure ℝ)] ℂ) →ₗ[ℂ] (ℝ →₁[(volume : Measure ℝ)] ℂ),
      (∀ f, ‖T f‖ ≤ ‖f‖) ∧ (∀ f, eLpNorm (T f) ∞ volume ≤ eLpNorm f ∞ volume) :=
  ⟨LinearMap.id, fun _ => le_rfl, fun _ => le_rfl⟩

/-- A non-identity, non-positive example on any σ-finite space: `T f = -(1/2) • f` satisfies both
hypotheses. -/
example (X : Type) [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] :
    ∃ T : (X →₁[μ] ℂ) →ₗ[ℂ] (X →₁[μ] ℂ),
      (∀ f, ‖T f‖ ≤ ‖f‖) ∧ (∀ f, eLpNorm (T f) ∞ μ ≤ eLpNorm f ∞ μ) := by
  refine ⟨(-(1 / 2 : ℂ)) • LinearMap.id, fun f => ?_, fun f => ?_⟩
  · simp only [LinearMap.smul_apply, LinearMap.id_apply, norm_smul]
    have h : ‖(-(1 / 2 : ℂ))‖ ≤ 1 := by norm_num
    exact mul_le_of_le_one_left (norm_nonneg _) h
  · simp only [LinearMap.smul_apply, LinearMap.id_apply]
    rw [eLpNorm_congr_ae (Lp.coeFn_smul _ _), eLpNorm_const_smul]
    have h : ‖(-(1 / 2 : ℂ))‖ₑ ≤ 1 := by
      rw [← ofReal_norm]; norm_num
    exact mul_le_of_le_one_left (zero_le) h

end TuriMath.DunfordSchwartz.A
