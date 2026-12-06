import Mathlib

/-!
# Order completeness of `L¹` for directed families (used in Lemma DS1)

An upward-directed, norm-bounded family of nonnegative elements of real `L¹(X, μ)` has a least
upper bound, which is the `L¹`-limit of a monotone sequence from the family.
-/

namespace TuriMath.DunfordSchwartz.Lemmas

open MeasureTheory Filter Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A.e. pointwise inequalities pass to `L¹`-limits. -/
lemma isClosed_ae_le (b : X → ℝ) : IsClosed {u : X →₁[μ] ℝ | ∀ᵐ x ∂μ, u x ≤ b x} := by
  refine IsSeqClosed.isClosed fun u u0 hu htend => ?_
  obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp htend).exists_seq_tendsto_ae
  filter_upwards [ae_all_iff.mpr hu, hφ] with x hx hφx
  exact le_of_tendsto hφx (Eventually.of_forall fun n => hx (φ n))

lemma isClosed_ae_norm_le {E : Type*} [NormedAddCommGroup E] (b : X → ℝ) :
    IsClosed {u : X →₁[μ] E | ∀ᵐ x ∂μ, ‖u x‖ ≤ b x} := by
  refine IsSeqClosed.isClosed fun u u0 hu htend => ?_
  obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp htend).exists_seq_tendsto_ae
  filter_upwards [ae_all_iff.mpr hu, hφ] with x hx hφx
  exact le_of_tendsto (hφx.norm) (Eventually.of_forall fun n => hx (φ n))

/-- On nonnegative elements the `L¹` norm is the integral. -/
lemma norm_eq_integral_of_nonneg {u : X →₁[μ] ℝ} (hu : 0 ≤ u) : ‖u‖ = ∫ x, u x ∂μ := by
  rw [L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [(Lp.coeFn_nonneg u).mpr hu] with x hx
  exact Real.norm_of_nonneg hx

lemma norm_mono_of_nonneg {a b : X →₁[μ] ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) : ‖a‖ ≤ ‖b‖ :=
  HasSolidNorm.solid (by rwa [abs_of_nonneg h0, abs_of_nonneg (h0.trans hab)])

lemma norm_sub_of_le {a b : X →₁[μ] ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) : ‖b - a‖ = ‖b‖ - ‖a‖ := by
  have h1 : 0 ≤ b - a := sub_nonneg.mpr hab
  have h0' : 0 ≤ b := h0.trans hab
  rw [norm_eq_integral_of_nonneg h1, norm_eq_integral_of_nonneg h0',
    norm_eq_integral_of_nonneg h0, ← integral_sub (L1.integrable_coeFn _) (L1.integrable_coeFn _)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub b a] with x hx
  exact hx

theorem exists_isLUB_directed (D : Set (X →₁[μ] ℝ)) (hne : D.Nonempty) (hnn : ∀ d ∈ D, 0 ≤ d)
    (hdir : DirectedOn (· ≤ ·) D) (C : ℝ) (hC : ∀ d ∈ D, ‖d‖ ≤ C) :
    ∃ s : X →₁[μ] ℝ, IsLUB D s ∧ ‖s‖ ≤ C ∧ ∃ e : ℕ → X →₁[μ] ℝ, (∀ n, e n ∈ D) ∧
      Tendsto e atTop (𝓝 s) := by
  set s₀ : ℝ := sSup (norm '' D) with hs₀
  have hbdd : BddAbove (norm '' D) := ⟨C, by rintro _ ⟨d, hd, rfl⟩; exact hC d hd⟩
  have hne' : (norm '' D).Nonempty := hne.image _
  have hle : ∀ d ∈ D, ‖d‖ ≤ s₀ := fun d hd => le_csSup hbdd ⟨d, hd, rfl⟩
  have hex : ∀ n : ℕ, ∃ d ∈ D, s₀ - 1 / ((n : ℝ) + 1) < ‖d‖ := by
    intro n
    have : s₀ - 1 / ((n : ℝ) + 1) < s₀ := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨_, ⟨d, hd, rfl⟩, h⟩ := exists_lt_of_lt_csSup hne' this
    exact ⟨d, hd, h⟩
  choose d hdD hdn using hex
  -- a monotone sequence in `D` dominating `d n`
  have hstep : ∀ (n : ℕ) (a : D), ∃ b : D, a.1 ≤ b.1 ∧ d (n + 1) ≤ b.1 := by
    intro n a
    obtain ⟨b, hb, h1, h2⟩ := hdir a.1 a.2 (d (n + 1)) (hdD _)
    exact ⟨⟨b, hb⟩, h1, h2⟩
  choose f hf1 hf2 using hstep
  let e : ℕ → D := fun n => Nat.rec ⟨d 0, hdD 0⟩ (fun n a => f n a) n
  have he_succ : ∀ n, e (n + 1) = f n (e n) := fun n => rfl
  have e_mono : Monotone (fun n => (e n).1) :=
    monotone_nat_of_le_succ fun n => by rw [he_succ]; exact hf1 n (e n)
  have e_ge : ∀ n : ℕ, d n ≤ (e n).1 := by
    intro n; cases n with
    | zero => exact le_rfl
    | succ n => rw [he_succ]; exact hf2 n (e n)
  have e_nn : ∀ n : ℕ, 0 ≤ (e n).1 := fun n => hnn _ (e n).2
  have e_norm_ge : ∀ n : ℕ, s₀ - 1 / ((n : ℝ) + 1) < ‖(e n).1‖ := fun n =>
    (hdn n).trans_le (norm_mono_of_nonneg (hnn _ (hdD n)) (e_ge n))
  have e_norm_le : ∀ n : ℕ, ‖(e n).1‖ ≤ s₀ := fun n => hle _ (e n).2
  have hdist : ∀ n m, n ≤ m → dist (e m).1 (e n).1 ≤ 1 / ((n : ℝ) + 1) := by
    intro n m hnm
    rw [dist_eq_norm, norm_sub_of_le (e_nn n) (e_mono hnm)]
    have := e_norm_ge n
    have := e_norm_le m
    linarith
  have hcauchy : CauchySeq (fun n => (e n).1) := by
    refine cauchySeq_of_le_tendsto_0 (fun N => 2 / ((N : ℝ) + 1)) ?_ ?_
    · intro n m N hn hm
      have h1 := hdist N n hn
      have h2 := hdist N m hm
      calc dist (e n).1 (e m).1 ≤ dist (e n).1 (e N).1 + dist (e m).1 (e N).1 := by
            rw [dist_comm (e m).1]; exact dist_triangle _ _ _
        _ ≤ 2 / ((N : ℝ) + 1) := by
            have : 2 / ((N : ℝ) + 1) = 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) := by ring
            rw [this]; exact add_le_add h1 h2
    · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
      simpa [div_eq_mul_inv] using this
  obtain ⟨s, hs⟩ := cauchySeq_tendsto_of_complete hcauchy
  have e_le_s : ∀ n : ℕ, (e n).1 ≤ s := fun n =>
    ge_of_tendsto hs (eventually_atTop.2 ⟨n, fun m hm => e_mono hm⟩)
  refine ⟨s, ⟨fun x hx => ?_, fun b hb => ?_⟩, ?_, fun n => (e n).1, fun n => (e n).2, hs⟩
  · -- upper bound
    have hf : ∀ n : ℕ, ∃ g ∈ D, x ≤ g ∧ (e n).1 ≤ g := fun n => by
      obtain ⟨g, hg, h1, h2⟩ := hdir x hx (e n).1 (e n).2
      exact ⟨g, hg, h1, h2⟩
    choose g hgD hg1 hg2 using hf
    have hgs : Tendsto g atTop (𝓝 s) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have hsd : Tendsto (fun n : ℕ => dist (e n).1 s) atTop (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.mp hs
      have hb : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) + dist (e n).1 s) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add hsd
      refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hb
      calc dist (g n) s ≤ dist (g n) (e n).1 + dist (e n).1 s := dist_triangle _ _ _
        _ ≤ _ := by
          refine add_le_add ?_ le_rfl
          rw [dist_eq_norm, norm_sub_of_le (e_nn n) (hg2 n)]
          have := e_norm_ge n
          have := hle _ (hgD n)
          linarith
    exact ge_of_tendsto' hgs hg1
  · exact le_of_tendsto' hs fun n => hb (e n).2
  · exact le_of_tendsto' hs.norm fun n => hC _ (e n).2

end TuriMath.DunfordSchwartz.Lemmas
