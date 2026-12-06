import Mathlib
import Theorems.DunfordSchwartz.Lemmas.LinearModulus

/-!
# Lemma DS4: a.e. convergence of averages on a class that is dense in `L²`
-/

namespace TuriMath.DunfordSchwartz.Lemmas

open MeasureTheory Filter Topology Function
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-! ### Step 1: Cauchy–Schwarz for a positive `L¹`–`L^∞` contraction -/

/-- Restriction of a real `L¹` function to a measurable set. -/
noncomputable def indL1 (u : X →₁[μ] ℝ) {E : Set X} (hE : MeasurableSet E) : X →₁[μ] ℝ :=
  (MemLp.indicator hE.nullMeasurableSet (Lp.memLp u)).toLp (E.indicator u)

lemma indL1_ae (u : X →₁[μ] ℝ) {E : Set X} (hE : MeasurableSet E) :
    indL1 u hE =ᵐ[μ] E.indicator u := MemLp.coeFn_toLp _

lemma cs_aux (M : (X →₁[μ] ℝ) →ₗ[ℝ] (X →₁[μ] ℝ)) (hpos : ∀ g, 0 ≤ g → 0 ≤ M g)
    (hinf : ∀ g, eLpNorm (M g) ∞ μ ≤ eLpNorm g ∞ μ)
    (u u2 : X →₁[μ] ℝ) (hu2 : u2 =ᵐ[μ] fun x => (u x) ^ 2)
    {E : Set X} (hE : MeasurableSet E) (hμE : μ E ≠ ∞) :
    ∀ᵐ x ∂μ, (M (indL1 u hE) x) ^ 2 ≤ M u2 x := by
  set eE : X →₁[μ] ℝ := indicatorConstLp 1 hE hμE (1 : ℝ) with heE
  have heE_ae : eE =ᵐ[μ] E.indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
  have hMe : ∀ᵐ x ∂μ, M eE x ≤ 1 := by
    have h1 : eLpNorm eE ∞ μ ≤ 1 := by
      rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
      refine (eLpNormEssSup_le_of_ae_bound (C := 1) ?_).trans (by simp)
      filter_upwards [heE_ae] with x hx
      rw [hx]; by_cases h : x ∈ E <;> simp [h]
    have h2 := (hinf eE).trans h1
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)] at h2
    filter_upwards [ae_le_eLpNormEssSup (f := ⇑(M eE)) (μ := μ)] with x hx
    have := hx.trans h2
    have h3 : ‖M eE x‖ₑ ≤ 1 := this
    have h4 : ‖M eE x‖ ≤ 1 := by
      simpa [← ofReal_norm] using h3
    exact (le_abs_self _).trans h4
  have key : ∀ t : ℚ, ∀ᵐ x ∂μ, 0 ≤ M u2 x - 2 * (t : ℝ) * M (indL1 u hE) x + (t : ℝ) ^ 2 := by
    intro t
    set q : X →₁[μ] ℝ := u2 - (2 * (t : ℝ)) • indL1 u hE + ((t : ℝ) ^ 2) • eE with hq
    have hq0 : 0 ≤ q := by
      rw [← Lp.coeFn_nonneg]
      filter_upwards [Lp.coeFn_add (u2 - (2 * (t : ℝ)) • indL1 u hE) (((t : ℝ) ^ 2) • eE),
        Lp.coeFn_sub u2 ((2 * (t : ℝ)) • indL1 u hE), Lp.coeFn_smul (2 * (t : ℝ)) (indL1 u hE),
        Lp.coeFn_smul ((t : ℝ) ^ 2) eE, hu2, indL1_ae u hE, heE_ae] with x a b c d e f g
      rw [hq, a, Pi.add_apply, b, Pi.zero_apply, d, Pi.sub_apply, c, Pi.smul_apply, Pi.smul_apply, e, f, g]
      by_cases h : x ∈ E
      · simp only [Set.indicator_of_mem h, smul_eq_mul]
        nlinarith [sq_nonneg (u x - t)]
      · simp only [Set.indicator_of_notMem h, smul_eq_mul]
        nlinarith [sq_nonneg (u x)]
    have hMq : M q = M u2 - (2 * (t : ℝ)) • M (indL1 u hE) + ((t : ℝ) ^ 2) • M eE := by
      rw [hq]; simp [map_add, map_sub, map_smul]
    have h0 := hpos q hq0
    rw [hMq, ← Lp.coeFn_nonneg] at h0
    filter_upwards [h0, hMe,
      Lp.coeFn_add (M u2 - (2 * (t : ℝ)) • M (indL1 u hE)) (((t : ℝ) ^ 2) • M eE),
      Lp.coeFn_sub (M u2) ((2 * (t : ℝ)) • M (indL1 u hE)),
      Lp.coeFn_smul (2 * (t : ℝ)) (M (indL1 u hE)),
      Lp.coeFn_smul ((t : ℝ) ^ 2) (M eE)] with x a b c d e f
    rw [c, Pi.add_apply, d, Pi.sub_apply, e, Pi.smul_apply, f, Pi.smul_apply] at a
    simp only [Pi.zero_apply, smul_eq_mul] at a
    nlinarith [sq_nonneg (t : ℝ)]
  have hall : ∀ᵐ x ∂μ, ∀ t : ℚ, 0 ≤ M u2 x - 2 * (t : ℝ) * M (indL1 u hE) x + (t : ℝ) ^ 2 :=
    ae_all_iff.mpr key
  filter_upwards [hall] with x hx
  have hcl : ∀ t : ℝ, 0 ≤ M u2 x - 2 * t * M (indL1 u hE) x + t ^ 2 := by
    have hc : IsClosed {t : ℝ | 0 ≤ M u2 x - 2 * t * M (indL1 u hE) x + t ^ 2} :=
      isClosed_le continuous_const (by fun_prop)
    intro t
    have : closure (Set.range ((↑) : ℚ → ℝ)) ⊆ {t : ℝ | 0 ≤ M u2 x - 2 * t * M (indL1 u hE) x + t ^ 2} :=
      hc.closure_subset_iff.mpr (by rintro _ ⟨q, rfl⟩; exact hx q)
    rw [Rat.denseRange_cast.closure_eq] at this
    exact this (Set.mem_univ t)
  have := hcl (M (indL1 u hE) x)
  nlinarith

/-- Cauchy–Schwarz for a positive `L¹`–`L^∞` contraction: `(M u)² ≤ M (u²)` for `u ≥ 0`. -/
lemma cs_pos (M : (X →₁[μ] ℝ) →ₗ[ℝ] (X →₁[μ] ℝ)) (hpos : ∀ g, 0 ≤ g → 0 ≤ M g)
    (hinf : ∀ g, eLpNorm (M g) ∞ μ ≤ eLpNorm g ∞ μ) (hL1 : ∀ g, ‖M g‖ ≤ ‖g‖)
    (u u2 : X →₁[μ] ℝ) (hu : 0 ≤ u) (hu2 : u2 =ᵐ[μ] fun x => (u x) ^ 2) :
    ∀ᵐ x ∂μ, (M u x) ^ 2 ≤ M u2 x := by
  have hmeas : Measurable (⇑u) := (Lp.stronglyMeasurable u).measurable
  have hE : ∀ j : ℕ, MeasurableSet {x | 1 / ((j : ℝ) + 1) < u x} := fun j =>
    measurableSet_lt measurable_const hmeas
  have hfin : ∀ j : ℕ, μ {x | 1 / ((j : ℝ) + 1) < u x} ≠ ∞ := by
    intro j
    have := (L1.integrable_coeFn u).measure_norm_ge_lt_top (ε := 1 / ((j : ℝ) + 1)) (by positivity)
    refine ne_top_of_le_ne_top this.ne (measure_mono ?_)
    intro x hx
    exact (le_of_lt (show 1 / ((j : ℝ) + 1) < u x from hx)).trans (Real.le_norm_self _)
  have hj := fun j => cs_aux M hpos hinf u u2 hu2 (hE j) (hfin j)
  have hu0 : ∀ᵐ x ∂μ, 0 ≤ u x := Lp.coeFn_nonneg u |>.mpr hu
  have hlim : Tendsto (fun j => indL1 u (hE j)) atTop (𝓝 u) := by
    refine tendsto_L1_of_dominated _ u (fun x => ‖u x‖) (L1.integrable_coeFn u).norm
      (fun n => ?_) ?_
    · filter_upwards [indL1_ae u (hE n)] with x hx
      rw [hx]
      by_cases h : x ∈ {x | 1 / ((n : ℝ) + 1) < u x}
      · rw [Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h, norm_zero]; exact norm_nonneg _
    · filter_upwards [hu0, ae_all_iff.mpr (fun j => indL1_ae u (hE j))] with x h0 hx
      rcases h0.eq_or_lt with h | h
      · refine tendsto_const_nhds.congr (fun j => ?_)
        rw [hx j]; simp [Set.indicator, ← h]
      · have : ∀ᶠ j : ℕ in atTop, 1 / ((j : ℝ) + 1) < u x := by
          have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
          exact this.eventually (gt_mem_nhds h)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [this] with j hj'
        rw [hx j, Set.indicator_of_mem (show x ∈ {x | 1 / ((j : ℝ) + 1) < u x} from hj')]
  have hlim2 : Tendsto (fun j => M (indL1 u (hE j))) atTop (𝓝 (M u)) := by
    rw [tendsto_iff_dist_tendsto_zero] at hlim ⊢
    refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) hlim
    rw [dist_eq_norm, ← map_sub]
    exact (hL1 _).trans (le_of_eq (dist_eq_norm _ _).symm)
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hlim2).exists_seq_tendsto_ae
  filter_upwards [hns, ae_all_iff.mpr hj] with x h1 h2
  exact le_of_tendsto ((h1.pow 2)) (Eventually.of_forall fun i => h2 (ns i))

/-! ### Step 1b: `T` contracts `L¹ ∩ L²` in the `L²` norm -/

lemma sq_toReal_eLpNorm {E : Type*} [NormedAddCommGroup E] {f : X → E} (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofReal (by positivity)]
  have h0 : 0 ≤ ∫ x, ‖f x‖ ^ (ENNReal.toReal 2) ∂μ := by positivity
  simp only [ENNReal.toReal_ofNat] at h0 ⊢
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num

/-- `T` is an `L²`-contraction on `L¹ ∩ L²`. -/
lemma l2_contraction (T : (X →₁[μ] ℂ) →ₗ[ℂ] (X →₁[μ] ℂ))
    (hT1 : ∀ f, ‖T f‖ ≤ ‖f‖) (hTinf : ∀ f, eLpNorm (T f) ∞ μ ≤ eLpNorm f ∞ μ)
    (f : X →₁[μ] ℂ) (hf : MemLp f 2 μ) :
    MemLp (T f) 2 μ ∧ eLpNorm (T f) 2 μ ≤ eLpNorm f 2 μ := by
  obtain ⟨M, hpos, -, hmod, hML1, hMinf⟩ := exists_linear_modulus T hT1 hTinf
  set u := absC f with hu
  have hu0 : 0 ≤ u := absC_nonneg f
  have huL2 : MemLp (⇑u) 2 μ := by
    refine (memLp_congr_ae (absC_ae f)).mpr hf.norm
  set u2 : X →₁[μ] ℝ := huL2.integrable_sq.toL1 (fun x => (u x) ^ 2) with hu2
  have hu2ae : u2 =ᵐ[μ] fun x => (u x) ^ 2 := Integrable.coeFn_toL1 _
  have hcs := cs_pos M hpos hMinf hML1 u u2 hu0 hu2ae
  have hpt : ∀ᵐ x ∂μ, ‖(T f) x‖ ^ 2 ≤ M u2 x := by
    filter_upwards [hcs, absC_ae (T f), (Lp.coeFn_le _ _).mpr (hmod f)] with x h1 h2 h3
    have h4 : ‖(T f) x‖ ≤ M u x := by rw [← h2]; exact h3
    exact (pow_le_pow_left₀ (norm_nonneg _) h4 2).trans h1
  have hint : Integrable (fun x => ‖(T f) x‖ ^ 2) μ := by
    refine (L1.integrable_coeFn (M u2)).mono' ?_ ?_
    · exact (Lp.aestronglyMeasurable (T f)).norm.pow 2
    · filter_upwards [hpt] with x hx
      rw [Real.norm_of_nonneg (by positivity)]; exact hx
  have hmem : MemLp (T f) 2 μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (T f))).mpr hint
  refine ⟨hmem, ?_⟩
  have hu2nn : 0 ≤ u2 := by
    rw [← Lp.coeFn_nonneg]
    filter_upwards [hu2ae] with x hx
    rw [hx]; exact sq_nonneg _
  have hMu2nn : 0 ≤ M u2 := hpos _ hu2nn
  have hint2 : ∫ x, ‖(T f) x‖ ^ 2 ∂μ ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := by
    calc ∫ x, ‖(T f) x‖ ^ 2 ∂μ ≤ ∫ x, M u2 x ∂μ :=
          integral_mono_ae hint (L1.integrable_coeFn _) hpt
      _ = ‖M u2‖ := (norm_eq_integral_of_nonneg hMu2nn).symm
      _ ≤ ‖u2‖ := hML1 _
      _ = ∫ x, u2 x ∂μ := norm_eq_integral_of_nonneg hu2nn
      _ = ∫ x, ‖f x‖ ^ 2 ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [hu2ae, absC_ae f] with x h1 h2
          rw [h1, hu, h2]
  have h5 := sq_toReal_eLpNorm hmem
  have h6 := sq_toReal_eLpNorm hf
  have h7 : (eLpNorm (T f) 2 μ).toReal ≤ (eLpNorm f 2 μ).toReal := by
    apply le_of_sq_le_sq _ ENNReal.toReal_nonneg
    · rw [h5, h6]; exact hint2
  exact (ENNReal.toReal_le_toReal hmem.eLpNorm_ne_top hf.eLpNorm_ne_top).mp h7

/-! ### Step 2: the operator on `L²` -/

/-- `L¹ ∩ L²` as a subspace of complex `L²`. -/
def E2 (μ : Measure X) : Submodule ℂ (Lp ℂ 2 μ) where
  carrier := {f | MemLp (⇑f) 1 μ}
  add_mem' := fun {a b} ha hb => (MemLp.add ha hb).ae_eq (Lp.coeFn_add a b).symm
  zero_mem' := (MemLp.zero (p := 1)).ae_eq (Lp.coeFn_zero ℂ 2 μ).symm
  smul_mem' := fun c f hf => (hf.const_smul c).ae_eq (Lp.coeFn_smul c f).symm

lemma E2.memLp (f : E2 μ) : MemLp (⇑(f : Lp ℂ 2 μ)) 1 μ := f.2

/-- The `L¹` class of an element of `L¹ ∩ L²`. -/
noncomputable def toL1 (f : E2 μ) : X →₁[μ] ℂ := (E2.memLp f).toLp _

lemma toL1_ae (f : E2 μ) : toL1 f =ᵐ[μ] (f : Lp ℂ 2 μ) := MemLp.coeFn_toLp _

lemma toL1_memLp2 (f : E2 μ) : MemLp (⇑(toL1 f)) 2 μ :=
  (Lp.memLp (f : Lp ℂ 2 μ)).ae_eq (toL1_ae f).symm

lemma toL1_add (f g : E2 μ) : toL1 (f + g) = toL1 f + toL1 g := by
  refine Lp.ext ?_
  filter_upwards [toL1_ae (f + g), toL1_ae f, toL1_ae g, Lp.coeFn_add (toL1 f) (toL1 g),
    Lp.coeFn_add (f : Lp ℂ 2 μ) g] with x a b c d e
  have h : ((f + g : E2 μ) : Lp ℂ 2 μ) = (f : Lp ℂ 2 μ) + g := rfl
  rw [a, d, Pi.add_apply, b, c, h, e, Pi.add_apply]

lemma toL1_smul (c : ℂ) (f : E2 μ) : toL1 (c • f) = c • toL1 f := by
  refine Lp.ext ?_
  filter_upwards [toL1_ae (c • f), toL1_ae f, Lp.coeFn_smul c (toL1 f),
    Lp.coeFn_smul c (f : Lp ℂ 2 μ)] with x a b d e
  have h : ((c • f : E2 μ) : Lp ℂ 2 μ) = c • (f : Lp ℂ 2 μ) := rfl
  rw [a, d, Pi.smul_apply, b, h, e, Pi.smul_apply]

section Op

variable (T : (X →₁[μ] ℂ) →ₗ[ℂ] (X →₁[μ] ℂ))
  (hT1 : ∀ f, ‖T f‖ ≤ ‖f‖) (hTinf : ∀ f, eLpNorm (T f) ∞ μ ≤ eLpNorm f ∞ μ)

include hT1 hTinf in
lemma TE_memLp2 (f : E2 μ) : MemLp (⇑(T (toL1 f))) 2 μ :=
  (l2_contraction T hT1 hTinf (toL1 f) (toL1_memLp2 f)).1

/-- `T` as an operator on `L¹ ∩ L²`, as an element of `L²`. -/
noncomputable def TL2 (f : E2 μ) : Lp ℂ 2 μ := (TE_memLp2 T hT1 hTinf f).toLp _

lemma TL2_ae (f : E2 μ) : TL2 T hT1 hTinf f =ᵐ[μ] T (toL1 f) := MemLp.coeFn_toLp _

lemma TL2_mem (f : E2 μ) : TL2 T hT1 hTinf f ∈ E2 μ :=
  (Lp.memLp (T (toL1 f))).ae_eq (TL2_ae T hT1 hTinf f).symm

/-- `T` as a linear operator on `L¹ ∩ L²`. -/
noncomputable def TE : E2 μ →ₗ[ℂ] E2 μ where
  toFun f := ⟨TL2 T hT1 hTinf f, TL2_mem T hT1 hTinf f⟩
  map_add' f g := by
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [TL2_ae T hT1 hTinf (f + g), TL2_ae T hT1 hTinf f, TL2_ae T hT1 hTinf g,
      Lp.coeFn_add (TL2 T hT1 hTinf f) (TL2 T hT1 hTinf g),
      Lp.coeFn_add (T (toL1 f)) (T (toL1 g))] with x a b c d e
    show TL2 T hT1 hTinf (f + g) x = (TL2 T hT1 hTinf f + TL2 T hT1 hTinf g) x
    rw [a, d, Pi.add_apply, b, c, toL1_add, map_add, e, Pi.add_apply]
  map_smul' c f := by
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [TL2_ae T hT1 hTinf (c • f), TL2_ae T hT1 hTinf f,
      Lp.coeFn_smul c (TL2 T hT1 hTinf f), Lp.coeFn_smul c (T (toL1 f))] with x a b d e
    show TL2 T hT1 hTinf (c • f) x = (c • TL2 T hT1 hTinf f) x
    rw [a, d, Pi.smul_apply, b, toL1_smul, map_smul, e, Pi.smul_apply]

lemma TE_coe (f : E2 μ) : ((TE T hT1 hTinf f : E2 μ) : Lp ℂ 2 μ) = TL2 T hT1 hTinf f := rfl

lemma toL1_TE (f : E2 μ) : toL1 (TE T hT1 hTinf f) = T (toL1 f) := by
  refine Lp.ext ?_
  filter_upwards [toL1_ae (TE T hT1 hTinf f), TL2_ae T hT1 hTinf f] with x a b
  rw [a, TE_coe, b]

lemma norm_TE (f : E2 μ) : ‖((TE T hT1 hTinf f : E2 μ) : Lp ℂ 2 μ)‖ ≤ ‖(f : Lp ℂ 2 μ)‖ := by
  rw [TE_coe, Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.memLp _).eLpNorm_ne_top ?_
  rw [eLpNorm_congr_ae (TL2_ae T hT1 hTinf f), ← eLpNorm_congr_ae (toL1_ae f)]
  exact (l2_contraction T hT1 hTinf (toL1 f) (toL1_memLp2 f)).2

end Op

/-- `L¹ ∩ L²` is dense in `L²`. -/
lemma E2_dense (μ : Measure X) : Dense ((E2 μ : Submodule ℂ (Lp ℂ 2 μ)) : Set (Lp ℂ 2 μ)) := by
  have hd := (Lp.simpleFunc.isDenseEmbedding (E := ℂ) (μ := μ) (p := 2) ENNReal.ofNat_ne_top).dense
  refine hd.mono ?_
  rintro _ ⟨s, rfl⟩
  show MemLp (⇑(s : Lp ℂ 2 μ)) 1 μ
  have h2 : MemLp (Lp.simpleFunc.toSimpleFunc s) 2 μ := by
    refine (Lp.memLp (s : Lp ℂ 2 μ)).ae_eq ?_
    exact (Lp.simpleFunc.toSimpleFunc_eq_toFun s).symm
  have h3 := (SimpleFunc.memLp_iff_finMeasSupp (p := 2) two_ne_zero ENNReal.ofNat_ne_top).mp h2
  have h4 := (SimpleFunc.memLp_iff_finMeasSupp (p := 1) one_ne_zero ENNReal.one_ne_top).mpr h3
  exact h4.ae_eq (Lp.simpleFunc.toSimpleFunc_eq_toFun s)


/-- `toL1` as a linear map. -/
noncomputable def toL1ₗ (μ : Measure X) : E2 μ →ₗ[ℂ] (X →₁[μ] ℂ) where
  toFun := toL1
  map_add' := toL1_add
  map_smul' := toL1_smul

section Op2

variable (T : (X →₁[μ] ℂ) →ₗ[ℂ] (X →₁[μ] ℂ))
  (hT1 : ∀ f, ‖T f‖ ≤ ‖f‖) (hTinf : ∀ f, eLpNorm (T f) ∞ μ ≤ eLpNorm f ∞ μ)

lemma toL1ₗ_pow (k : ℕ) (f : E2 μ) :
    toL1ₗ μ ((TE T hT1 hTinf ^ k) f) = (T ^ k) (toL1ₗ μ f) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih]
    congr 1
    exact toL1_TE T hT1 hTinf f

/-- The `L²` extension of `T`. -/
noncomputable def T2 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (((E2 μ).subtype) ∘ₗ TE T hT1 hTinf).extendOfNorm (E2 μ).subtype

lemma E2_denseRange : DenseRange (E2 μ).subtype := by
  rw [DenseRange, show Set.range ⇑(E2 μ).subtype = ((E2 μ : Submodule ℂ (Lp ℂ 2 μ)) : Set _) from
    Subtype.range_coe]
  exact E2_dense μ

lemma T2_coe (f : E2 μ) : T2 T hT1 hTinf (f : Lp ℂ 2 μ) = ((TE T hT1 hTinf f : E2 μ) : Lp ℂ 2 μ) :=
  LinearMap.extendOfNorm_eq (E2_denseRange) ⟨1, fun x => by
    simpa using norm_TE T hT1 hTinf x⟩ f

lemma norm_T2_le : ‖T2 T hT1 hTinf‖ ≤ 1 :=
  LinearMap.opNorm_extendOfNorm_le (E2_denseRange) zero_le_one (fun x => by
    simpa using norm_TE T hT1 hTinf x)

lemma T2_iterate (k : ℕ) (f : E2 μ) :
    (T2 T hT1 hTinf)^[k] (f : Lp ℂ 2 μ) = (((TE T hT1 hTinf ^ k) f : E2 μ) : Lp ℂ 2 μ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', mul_apply_eq_comp]
    exact T2_coe T hT1 hTinf _

end Op2

/-! ### Step 3: a.e. convergence for invariant + coboundary -/

/-- Essentially bounded elements of `L¹`. -/
def Bnd (μ : Measure X) : Submodule ℂ (X →₁[μ] ℂ) where
  carrier := {g | MemLp (⇑g) ∞ μ}
  add_mem' := fun {a b} ha hb => (MemLp.add ha hb).ae_eq (Lp.coeFn_add a b).symm
  zero_mem' := (MemLp.zero (p := ∞)).ae_eq (Lp.coeFn_zero ℂ 1 μ).symm
  smul_mem' := fun c f hf => (hf.const_smul c).ae_eq (Lp.coeFn_smul c f).symm

section Coboundary

variable (T : (X →₁[μ] ℂ) →ₗ[ℂ] (X →₁[μ] ℂ))
  (hTinf : ∀ f, eLpNorm (T f) ∞ μ ≤ eLpNorm f ∞ μ)

include hTinf in
lemma Tpow_eLpNorm_le (k : ℕ) (g : X →₁[μ] ℂ) : eLpNorm ((T ^ k) g) ∞ μ ≤ eLpNorm g ∞ μ := by
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp]
    exact (ih (T g)).trans (hTinf g)

include hTinf in
lemma T_mem_Bnd {g : X →₁[μ] ℂ} (hg : g ∈ Bnd μ) : T g ∈ Bnd μ :=
  lt_of_le_of_lt (hTinf g) hg

include hTinf in
lemma Tpow_mem_Bnd (k : ℕ) {g : X →₁[μ] ℂ} (hg : g ∈ Bnd μ) : (T ^ k) g ∈ Bnd μ :=
  lt_of_le_of_lt (Tpow_eLpNorm_le T hTinf k g) hg

include hTinf in
lemma Tpow_ae_bound {g : X →₁[μ] ℂ} (hg : g ∈ Bnd μ) :
    ∀ᵐ x ∂μ, ∀ m : ℕ, ‖(T ^ m) g x‖ ≤ (eLpNorm g ∞ μ).toReal := by
  rw [ae_all_iff]
  intro m
  have h1 := Tpow_eLpNorm_le T hTinf m g
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)] at h1
  filter_upwards [ae_le_eLpNormEssSup (f := ⇑((T ^ m) g)) (μ := μ)] with x hx
  have h2 : ‖(T ^ m) g x‖ₑ ≤ eLpNorm g ∞ μ := hx.trans h1
  have h3 : ENNReal.ofReal ‖(T ^ m) g x‖ ≤ eLpNorm g ∞ μ := by rwa [ofReal_norm]
  exact (ENNReal.ofReal_le_iff_le_toReal hg.ne).mp h3

lemma sum_pow_inv (p g : X →₁[μ] ℂ) (hp : T p = p) (m : ℕ) :
    ∑ k ∈ Finset.range m, (T ^ k) (p + (g - T g)) = (m : ℂ) • p + (g - (T ^ m) g) := by
  have hpk : ∀ k : ℕ, (T ^ k) p = p := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, hp]
  have : ∀ k : ℕ, (T ^ k) (p + (g - T g)) = p + ((T ^ k) g - (T ^ (k + 1)) g) := by
    intro k
    rw [map_add, map_sub, hpk, pow_succ, mul_apply_eq_comp]
  rw [Finset.sum_congr rfl (fun k _ => this k), Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, Finset.sum_range_sub' (fun k => (T ^ k) g), Nat.cast_smul_eq_nsmul]
  simp

include hTinf in
/-- Averages of `p + (g - T g)` with `T p = p` and `g` bounded converge a.e. (to `p`). -/
lemma ae_conv_coboundary (p g : X →₁[μ] ℂ) (hp : T p = p) (hg : g ∈ Bnd μ) :
    ∀ᵐ x ∂μ, ∃ l : ℂ, Tendsto
      (fun n : ℕ => (n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, (T ^ k) (p + (g - T g)) x) atTop (𝓝 l) := by
  have hsum : ∀ n : ℕ, ∀ᵐ x ∂μ, ∑ k ∈ Finset.range n, (T ^ k) (p + (g - T g)) x =
      (n : ℂ) * p x + (g x - (T ^ n) g x) := by
    intro n
    have e := sum_pow_inv T p g hp n
    filter_upwards [Lp.coeFn_finsetSum (Finset.range n) (fun k => (T ^ k) (p + (g - T g))),
      Lp.coeFn_add ((n : ℂ) • p) (g - (T ^ n) g), Lp.coeFn_smul (n : ℂ) p,
      Lp.coeFn_sub g ((T ^ n) g)] with x a b c d
    rw [← Finset.sum_apply, ← a, e, b, Pi.add_apply, c, d, Pi.smul_apply, Pi.sub_apply]
    rfl
  filter_upwards [ae_all_iff.mpr hsum, Tpow_ae_bound T hTinf hg] with x h1 h2
  refine ⟨p x, ?_⟩
  set K : ℝ := (eLpNorm g ∞ μ).toReal
  have hlim : Tendsto (fun n : ℕ => (n : ℂ)⁻¹ * (g x - (T ^ n) g x)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n : ℕ => (‖g x‖ + K) / n) (fun n => ?_)
      (tendsto_const_div_atTop_nhds_zero_nat _)
    rw [norm_mul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
    gcongr
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (h2 n))
  have := (tendsto_const_nhds (x := p x)).add hlim
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [h1 n, mul_add, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hn), one_mul]

end Coboundary

/-! ### Step 4: mean ergodic theorem on `L²` and assembly -/

section Main

variable (T : (X →₁[μ] ℂ) →ₗ[ℂ] (X →₁[μ] ℂ))
  (hT1 : ∀ f, ‖T f‖ ≤ ‖f‖) (hTinf : ∀ f, eLpNorm (T f) ∞ μ ≤ eLpNorm f ∞ μ)

/-- Cesàro averages in `L¹ ∩ L²`. -/
noncomputable def avgE (n : ℕ) (f : E2 μ) : E2 μ :=
  (n : ℂ)⁻¹ • ∑ k ∈ Finset.range n, (TE T hT1 hTinf ^ k) f

lemma birkhoff_coe (n : ℕ) (f : E2 μ) :
    birkhoffAverage ℂ (T2 T hT1 hTinf) _root_.id n (f : Lp ℂ 2 μ) =
      ((avgE T hT1 hTinf n f : E2 μ) : Lp ℂ 2 μ) := by
  simp only [birkhoffAverage, birkhoffSum, avgE, Submodule.coe_smul, Submodule.coe_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  exact T2_iterate T hT1 hTinf k f

lemma vonNeumann (f : E2 μ) : ∃ P : Lp ℂ 2 μ, T2 T hT1 hTinf P = P ∧
    Tendsto (fun n : ℕ => ((avgE T hT1 hTinf n f : E2 μ) : Lp ℂ 2 μ)) atTop (𝓝 P) := by
  have := ContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection (𝕜 := ℂ)
    (T2 T hT1 hTinf) (norm_T2_le T hT1 hTinf) (f : Lp ℂ 2 μ)
  simp_rw [birkhoff_coe T hT1 hTinf] at this
  refine ⟨_, ?_, this⟩
  have hm := (((T2 T hT1 hTinf : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ).eqLocus
    (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)).orthogonalProjectionOnto (f : Lp ℂ 2 μ)).2
  rw [LinearMap.mem_eqLocus] at hm
  simpa using hm

lemma toL1_avgE (n : ℕ) (f : E2 μ) :
    toL1 (avgE T hT1 hTinf n f) = (n : ℂ)⁻¹ • ∑ k ∈ Finset.range n, (T ^ k) (toL1 f) := by
  have : toL1 (avgE T hT1 hTinf n f) = toL1ₗ μ (avgE T hT1 hTinf n f) := rfl
  rw [this, avgE, map_smul, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ => toL1ₗ_pow T hT1 hTinf k f

include hT1 in
lemma norm_Tpow_le (k : ℕ) (g : X →₁[μ] ℂ) : ‖(T ^ k) g‖ ≤ ‖g‖ := by
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp]
    exact (ih (T g)).trans (hT1 g)

include hT1 in
lemma norm_avg_le (n : ℕ) (g : X →₁[μ] ℂ) :
    ‖(n : ℂ)⁻¹ • ∑ k ∈ Finset.range n, (T ^ k) g‖ ≤ ‖g‖ := by
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · calc (n : ℝ)⁻¹ * ‖∑ k ∈ Finset.range n, (T ^ k) g‖
        ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ‖g‖ := by
          gcongr
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => norm_Tpow_le T hT1 k g)
      _ = ‖g‖ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ (by positivity), one_mul]

lemma eLpNorm_avgE_le (n : ℕ) (f : E2 μ) :
    eLpNorm (⇑((avgE T hT1 hTinf n f : E2 μ) : Lp ℂ 2 μ)) 1 μ ≤ ENNReal.ofReal ‖toL1 f‖ := by
  rw [← eLpNorm_congr_ae (toL1_ae (avgE T hT1 hTinf n f))]
  have : eLpNorm (⇑(toL1 (avgE T hT1 hTinf n f))) 1 μ = ‖toL1 (avgE T hT1 hTinf n f)‖ₑ :=
    (Lp.eNorm_def _).symm
  rw [this, ← ofReal_norm, toL1_avgE]
  exact ENNReal.ofReal_le_ofReal (norm_avg_le T hT1 n _)

lemma limit_memLp1 (f : E2 μ) (P : Lp ℂ 2 μ)
    (hP : Tendsto (fun n : ℕ => ((avgE T hT1 hTinf n f : E2 μ) : Lp ℂ 2 μ)) atTop (𝓝 P)) :
    MemLp (⇑P) 1 μ := by
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hP).exists_seq_tendsto_ae
  have h1 : eLpNorm (⇑P) 1 μ ≤ ENNReal.ofReal ‖toL1 f‖ := by
    rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable P)]
    calc ∫⁻ x, ‖P x‖ₑ ∂μ
        = ∫⁻ x, liminf (fun i => ‖((avgE T hT1 hTinf (ns i) f : E2 μ) : Lp ℂ 2 μ) x‖ₑ) atTop ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hae] with x hx
          exact (hx.eNorm.liminf_eq).symm
      _ ≤ liminf (fun i => ∫⁻ x, ‖((avgE T hT1 hTinf (ns i) f : E2 μ) : Lp ℂ 2 μ) x‖ₑ ∂μ) atTop :=
          lintegral_liminf_le' (fun i => (Lp.aestronglyMeasurable _).eNorm)
      _ ≤ ENNReal.ofReal ‖toL1 f‖ := by
          refine liminf_le_of_frequently_le' (Frequently.of_forall fun i => ?_)
          rw [← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
          exact eLpNorm_avgE_le T hT1 hTinf (ns i) f
  exact lt_of_le_of_lt h1 ENNReal.ofReal_lt_top

/-- The element `g` with `g - T g = f - (Cesàro average)`. -/
noncomputable def cobPrimitive (n : ℕ) (f : X →₁[μ] ℂ) : X →₁[μ] ℂ :=
  (n : ℂ)⁻¹ • ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range k, (T ^ j) f

lemma cobPrimitive_sub (n : ℕ) (hn : 0 < n) (f : X →₁[μ] ℂ) :
    cobPrimitive T n f - T (cobPrimitive T n f) =
      f - (n : ℂ)⁻¹ • ∑ k ∈ Finset.range n, (T ^ k) f := by
  have h1 : ∀ k : ℕ, (∑ j ∈ Finset.range k, (T ^ j) f) - T (∑ j ∈ Finset.range k, (T ^ j) f) =
      f - (T ^ k) f := by
    intro k
    rw [map_sum, ← Finset.sum_sub_distrib]
    have : ∀ j : ℕ, (T ^ j) f - T ((T ^ j) f) = (T ^ j) f - (T ^ (j + 1)) f := by
      intro j; rw [pow_succ', mul_apply_eq_comp]
    rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_range_sub' (fun j => (T ^ j) f)]
    simp
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [cobPrimitive, map_smul, ← smul_sub, map_sum, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, smul_sub, ← Nat.cast_smul_eq_nsmul ℂ n f, smul_smul,
    inv_mul_cancel₀ hn', one_smul]

lemma memLp_two_of_bnd {f : X →₁[μ] ℂ} (hf : f ∈ Bnd μ) : MemLp (⇑f) 2 μ := by
  rw [memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)]
  have hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ (eLpNorm f ∞ μ).toReal := by
    have h1 := Tpow_eLpNorm_le (LinearMap.id) (fun _ => le_rfl) 0 f
    simpa using (Tpow_ae_bound (LinearMap.id) (fun _ => le_rfl) hf).mono fun x hx => hx 0
  refine ((L1.integrable_coeFn f).norm.const_mul (eLpNorm f ∞ μ).toReal).mono' ?_ ?_
  · exact (Lp.aestronglyMeasurable f).norm.pow 2
  · filter_upwards [hb] with x hx
    rw [Real.norm_of_nonneg (by positivity), sq]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

include hT1 hTinf in
/-- **Lemma DS4.** Let `T` be a ℂ-linear operator on `L¹(X, μ; ℂ)` with `‖T‖₁ ≤ 1` and
`‖T‖_∞ ≤ 1`.  For every essentially bounded `f ∈ L¹` and `ε > 0` there is `h ∈ L¹` with
`‖h - f‖₂ < ε` such that the Cesàro averages of `h` converge a.e.  (`h` is "invariant +
coboundary of a bounded function".) -/
theorem exists_ae_class_L2 (f : X →₁[μ] ℂ) (hf : f ∈ Bnd μ) (ε : ℝ) (hε : 0 < ε) :
    ∃ h : X →₁[μ] ℂ, eLpNorm (⇑(h - f)) 2 μ < ENNReal.ofReal ε ∧
      ∀ᵐ x ∂μ, ∃ l : ℂ, Tendsto
        (fun n : ℕ => (n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, (T ^ k) h x) atTop (𝓝 l) := by
  have hf2 := memLp_two_of_bnd hf
  let f2 : E2 μ := ⟨hf2.toLp f, (Lp.memLp f).ae_eq (MemLp.coeFn_toLp hf2).symm⟩
  have hf2L1 : toL1 f2 = f := by
    refine Lp.ext ?_
    filter_upwards [toL1_ae f2, MemLp.coeFn_toLp hf2] with x a b
    rw [a]; exact b
  obtain ⟨P, hPfix, hPlim⟩ := vonNeumann T hT1 hTinf f2
  have hP1 := limit_memLp1 T hT1 hTinf f2 P hPlim
  let p2 : E2 μ := ⟨P, hP1⟩
  have hTE : TE T hT1 hTinf p2 = p2 :=
    Subtype.ext (by rw [← T2_coe T hT1 hTinf p2]; exact hPfix)
  have hTp : T (toL1 p2) = toL1 p2 := by rw [← toL1_TE T hT1 hTinf p2, hTE]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hPlim ε hε
  set n := max N 1 with hn
  have hn0 : 0 < n := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hdist := hN n (le_max_left _ _)
  set g := cobPrimitive T n f with hgdef
  have hg : g ∈ Bnd μ :=
    Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun j _ =>
      Tpow_mem_Bnd T hTinf j hf)
  refine ⟨toL1 p2 + (g - T g), ?_, ae_conv_coboundary T hTinf (toL1 p2) g hTp hg⟩
  have e1 : toL1 p2 + (g - T g) - f = toL1 p2 - toL1 (avgE T hT1 hTinf n f2) := by
    rw [toL1_avgE, hf2L1, hgdef, cobPrimitive_sub T n hn0 f]
    abel
  rw [e1]
  have e2 : ⇑(toL1 p2 - toL1 (avgE T hT1 hTinf n f2)) =ᵐ[μ]
      ⇑(P - ((avgE T hT1 hTinf n f2 : E2 μ) : Lp ℂ 2 μ)) := by
    filter_upwards [Lp.coeFn_sub (toL1 p2) (toL1 (avgE T hT1 hTinf n f2)),
      Lp.coeFn_sub P ((avgE T hT1 hTinf n f2 : E2 μ) : Lp ℂ 2 μ), toL1_ae p2,
      toL1_ae (avgE T hT1 hTinf n f2)] with x a b c d
    rw [a, Pi.sub_apply, b, Pi.sub_apply, c, d]
  rw [eLpNorm_congr_ae e2]
  have : eLpNorm (⇑(P - ((avgE T hT1 hTinf n f2 : E2 μ) : Lp ℂ 2 μ))) 2 μ =
      ‖P - ((avgE T hT1 hTinf n f2 : E2 μ) : Lp ℂ 2 μ)‖ₑ := (Lp.eNorm_def _).symm
  rw [this, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hε, ← dist_eq_norm, dist_comm]
  exact hdist

end Main

end TuriMath.DunfordSchwartz.Lemmas
