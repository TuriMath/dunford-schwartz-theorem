import Mathlib

/-!
# Dunford–Schwartz theorem — statement B (Gauss)

Source: Wikipedia, "Dunford–Schwartz theorem" (§Statement), quoted on
TuriMath/dunford-schwartz-theorem#1, citing Dunford–Schwartz, J. Rational Mech. Anal. 5 (1956).

This version is deliberately elementary:
* `‖T‖₁ ≤ 1` is written with integrals, `∫ ‖T f‖ ≤ ∫ ‖f‖`;
* `‖T‖_∞ ≤ 1` is written as "every a.e. bound `C` on `|f|` is also an a.e. bound on `|T f|`";
* `T^k` is the plain function iterate `(⇑T)^[k]`;
* "the limit exists" is written as the Cauchy property of the averages in `ℂ`, and it is
  asked for every choice of representatives `g k` of the classes `T^k f`.

## Line-by-line mapping (source → Lean)

* (issue notes) "an arbitrary σ-finite measure space (X, μ)" →
  `∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]`.
* (issue notes) complex scalars: "L¹" → `Lp ℂ 1 μ` (a.e.-classes of integrable `X → ℂ`).
* "T a linear operator from L¹ to L¹" → `T : Lp ℂ 1 μ →ₗ[ℂ] Lp ℂ 1 μ` (just linear; no
  continuity, positivity or underlying point map is assumed — continuity follows from the next line).
* "‖T‖₁ ≤ 1" → `∀ f, ∫ x, ‖T f x‖ ∂μ ≤ ∫ x, ‖f x‖ ∂μ` (the L¹ norm is `∫ ‖·‖`).
* "‖T‖_∞ ≤ 1" (on L¹ ∩ L^∞) → `∀ f C, (∀ᵐ x ∂μ, ‖f x‖ ≤ C) → ∀ᵐ x ∂μ, ‖T f x‖ ≤ C`.
  Taking `C = ‖f‖_∞` gives `‖T f‖_∞ ≤ ‖f‖_∞`; conversely `‖T f‖_∞ ≤ ‖f‖_∞ ≤ C`. If `f ∉ L^∞` no
  `C` exists and the line says nothing, as in the source.
* "T^k" → `(⇑T)^[k]`, so `T⁰ = id`.
* "(1/n) ∑_{k=0}^{n−1} T^k f" at a point `x`, for representatives `g k` of `T^k f` →
  `avg n x = (1/n) * ∑ k ∈ Finset.range n, g k x` (for `n = 0` this is `0`; irrelevant to a limit).
* "for all f ∈ L¹" → `∀ f : Lp ℂ 1 μ`; "for any choice of representatives" →
  `∀ g : ℕ → X → ℂ, (∀ k, g k =ᵐ[μ] (⇑T)^[k] f) → …`.
* "lim_{n→∞} … exists almost everywhere" → `∀ᵐ x ∂μ`, the sequence `n ↦ avg n x` is Cauchy:
  `∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ‖avg m x - avg n x‖ < ε` (same as convergence, `ℂ` is complete).
-/

open MeasureTheory Filter Topology

universe u

namespace TuriMath.DunfordSchwartz.B

/-- The Cesàro average `(1/n) ∑_{k<n} g k x` of a sequence of functions at a point. -/
noncomputable def avg {X : Type*} (g : ℕ → X → ℂ) (n : ℕ) (x : X) : ℂ :=
  (1 / (n : ℂ)) * ∑ k ∈ Finset.range n, g k x

/-- Dunford–Schwartz, elementary phrasing. -/
def Statement : Prop :=
  ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (T : Lp ℂ 1 μ →ₗ[ℂ] Lp ℂ 1 μ),
    (∀ f : Lp ℂ 1 μ, ∫ x, ‖T f x‖ ∂μ ≤ ∫ x, ‖f x‖ ∂μ) →
    (∀ (f : Lp ℂ 1 μ) (C : ℝ), (∀ᵐ x ∂μ, ‖f x‖ ≤ C) → ∀ᵐ x ∂μ, ‖T f x‖ ≤ C) →
    ∀ (f : Lp ℂ 1 μ) (g : ℕ → X → ℂ), (∀ k, g k =ᵐ[μ] ((⇑T)^[k] f : Lp ℂ 1 μ)) →
      ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ‖avg g m x - avg g n x‖ < ε

/-! ## Sanity section: the hypotheses can all hold at once -/

section Sanity

variable {X : Type u} [MeasurableSpace X] (μ : Measure X)

/-- `T = id` satisfies the `‖T‖₁ ≤ 1` hypothesis. -/
example : ∀ f : Lp ℂ 1 μ, ∫ x, ‖(LinearMap.id : Lp ℂ 1 μ →ₗ[ℂ] Lp ℂ 1 μ) f x‖ ∂μ ≤
    ∫ x, ‖f x‖ ∂μ := fun _ => le_rfl

/-- `T = id` satisfies the `‖T‖_∞ ≤ 1` hypothesis. -/
example : ∀ (f : Lp ℂ 1 μ) (C : ℝ), (∀ᵐ x ∂μ, ‖f x‖ ≤ C) →
    ∀ᵐ x ∂μ, ‖(LinearMap.id : Lp ℂ 1 μ →ₗ[ℂ] Lp ℂ 1 μ) f x‖ ≤ C := fun _ _ h => h

/-- `T = -id` also satisfies both hypotheses (not positive, so the statement covers it). -/
example : (∀ f : Lp ℂ 1 μ, ∫ x, ‖(-LinearMap.id : Lp ℂ 1 μ →ₗ[ℂ] Lp ℂ 1 μ) f x‖ ∂μ ≤
      ∫ x, ‖f x‖ ∂μ) ∧
    (∀ (f : Lp ℂ 1 μ) (C : ℝ), (∀ᵐ x ∂μ, ‖f x‖ ≤ C) →
      ∀ᵐ x ∂μ, ‖(-LinearMap.id : Lp ℂ 1 μ →ₗ[ℂ] Lp ℂ 1 μ) f x‖ ≤ C) := by
  simp only [LinearMap.neg_apply, LinearMap.id_apply]
  refine ⟨fun f => le_of_eq ?_, fun f C h => ?_⟩
  · refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_neg f] with x hx
    rw [hx, Pi.neg_apply, norm_neg]
  · filter_upwards [h, Lp.coeFn_neg f] with x hx hx'
    rwa [hx', Pi.neg_apply, norm_neg]

/-- The iterate is the intended `T^k`: `T⁰ f = f` and `T¹ f = T f`. -/
example (T : Lp ℂ 1 μ →ₗ[ℂ] Lp ℂ 1 μ) (f : Lp ℂ 1 μ) :
    (⇑T)^[0] f = f ∧ (⇑T)^[1] f = T f := ⟨rfl, rfl⟩

/-- For `T = id` and a constant representative `g k = fun _ => c`, the average is `c` for
`n ≥ 1`, e.g. `n = 3`: `(1/3)(c + c + c) = c`. -/
example (c : ℂ) : avg (fun _ (_ : Unit) => c) 3 () = c := by
  simp [avg]

/-- For `T = -id`, `g k = (-1)^k`: `n = 4` gives `(1/4)(1 - 1 + 1 - 1) = 0`, and `n = 5` gives
`1/5`; these go to `0`, the expected limit. -/
example : avg (fun k (_ : Unit) => ((-1 : ℂ)) ^ k) 4 () = 0 ∧
    avg (fun k (_ : Unit) => ((-1 : ℂ)) ^ k) 5 () = 1 / 5 := by
  constructor <;> norm_num [avg, Finset.sum_range_succ]

/-- `avg` at `n = 0` is `0` (the harmless `1/0` convention). -/
example (g : ℕ → Unit → ℂ) : avg g 0 () = 0 := by simp [avg]

/-- Representatives exist: the canonical ones `g k = ⇑((⇑T)^[k] f)` satisfy the hypothesis. -/
example (T : Lp ℂ 1 μ →ₗ[ℂ] Lp ℂ 1 μ) (f : Lp ℂ 1 μ) :
    ∀ k, (fun k => ⇑((⇑T)^[k] f)) k =ᵐ[μ] ((⇑T)^[k] f : Lp ℂ 1 μ) :=
  fun _ => Filter.EventuallyEq.rfl

/-- A σ-finite space with a nonzero measure: the hypotheses are met on `Unit` with `dirac ()`. -/
example : SigmaFinite (Measure.dirac () : Measure Unit) := inferInstance

end Sanity

end TuriMath.DunfordSchwartz.B
