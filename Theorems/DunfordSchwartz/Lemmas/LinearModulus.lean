import Mathlib
import Theorems.DunfordSchwartz.Lemmas.L1Sup

/-!
# Lemma DS1: the linear modulus of an `L¹`–`L^∞` contraction

Let `T` be a ℂ-linear operator on complex `L¹(X, μ)` with `‖T f‖₁ ≤ ‖f‖₁`.  For `g ≥ 0` in real
`L¹` put `D g` = the set of partition sums `∑ᵢ |T(1_{Aᵢ} g)|` over finite measurable partitions
`(Aᵢ)` of `X`.  `D g` is upward directed with `‖·‖₁ ≤ ‖g‖₁`, so it has a least upper bound `S g` in
the lattice `L¹` (`exists_isLUB_directed`).  We show `S` is additive and positively homogeneous on
`g ≥ 0`, extend it to a real-linear map `M = |T|`, and prove the three properties of DS1.
-/

namespace TuriMath.DunfordSchwartz.Lemmas

open MeasureTheory Filter Topology
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-! ### Basic constructions -/

/-- Pointwise modulus `|f|` of a complex `L¹` function, as an element of real `L¹`. -/
noncomputable def absC (f : X →₁[μ] ℂ) : X →₁[μ] ℝ :=
  (Lp.memLp f).norm.toLp (fun x => ‖f x‖)

lemma absC_ae (f : X →₁[μ] ℂ) : absC f =ᵐ[μ] fun x => ‖f x‖ :=
  MemLp.coeFn_toLp _

lemma absC_nonneg (f : X →₁[μ] ℂ) : 0 ≤ absC f := by
  rw [← Lp.coeFn_nonneg]
  filter_upwards [absC_ae f] with x hx
  simp [hx]

lemma norm_absC (f : X →₁[μ] ℂ) : ‖absC f‖ = ‖f‖ := by
  rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [absC_ae f] with x hx
  simp [hx]

lemma absC_finset_sum_le {ι : Type*} (s : Finset ι) (y : ι → X →₁[μ] ℂ) :
    absC (∑ i ∈ s, y i) ≤ ∑ i ∈ s, absC (y i) := by
  rw [← Lp.coeFn_le]
  have h1 := absC_ae (∑ i ∈ s, y i)
  have h2 := Lp.coeFn_finsetSum s y
  have h3 : ∀ᵐ x ∂μ, ∀ i ∈ s, absC (y i) x = ‖y i x‖ := by
    exact (Filter.eventually_all_finset s).2 fun i _ => absC_ae (y i)
  have h4 := Lp.coeFn_finsetSum s (fun i => absC (y i))
  filter_upwards [h1, h2, h3, h4] with x a b c d
  rw [a, d, Finset.sum_apply]
  simp only [b, Finset.sum_apply]
  calc ‖∑ i ∈ s, (y i) x‖ ≤ ∑ i ∈ s, ‖(y i) x‖ := norm_sum_le _ _
    _ = _ := Finset.sum_congr rfl fun i hi => (c i hi).symm

lemma absC_add_le (f k : X →₁[μ] ℂ) : absC (f + k) ≤ absC f + absC k := by
  rw [← Lp.coeFn_le]
  filter_upwards [absC_ae (f + k), absC_ae f, absC_ae k, Lp.coeFn_add f k,
    Lp.coeFn_add (absC f) (absC k)] with x a b c d e
  rw [e, Pi.add_apply, a, b, c, d]
  exact norm_add_le _ _

lemma absC_smul {c : ℝ} (hc : 0 ≤ c) (f : X →₁[μ] ℂ) : absC ((c : ℂ) • f) = c • absC f := by
  refine Lp.ext ?_
  filter_upwards [absC_ae ((c : ℂ) • f), absC_ae f, Lp.coeFn_smul (c : ℂ) f,
    Lp.coeFn_smul c (absC f)] with x a b d e
  rw [a, e, Pi.smul_apply, b, d, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hc]
  rfl

/-- Complexification of a real `L¹` function. -/
noncomputable def toC : (X →₁[μ] ℝ) →ₗ[ℝ] (X →₁[μ] ℂ) :=
  Complex.ofRealCLM.compLpₗ 1 μ

lemma toC_ae (g : X →₁[μ] ℝ) : toC g =ᵐ[μ] fun x => ((g x : ℝ) : ℂ) := by
  have := Complex.ofRealCLM.coeFn_compLp g
  filter_upwards [this] with x hx
  simpa [toC, ContinuousLinearMap.compLpₗ] using hx

open scoped Classical in
/-- Restriction of an `L¹` function to a set (zero if the set is not measurable). -/
noncomputable def cut (A : Set X) (h : X →₁[μ] ℂ) : X →₁[μ] ℂ :=
  if hA : MeasurableSet A then
    ((Lp.memLp h).indicator hA.nullMeasurableSet).toLp (A.indicator h)
  else 0

lemma cut_ae {A : Set X} (hA : MeasurableSet A) (h : X →₁[μ] ℂ) :
    cut A h =ᵐ[μ] A.indicator h := by
  simp only [cut, hA, ↓reduceDIte]; exact MemLp.coeFn_toLp _

lemma cut_add {A : Set X} (hA : MeasurableSet A) (h k : X →₁[μ] ℂ) :
    cut A (h + k) = cut A h + cut A k := by
  refine Lp.ext ?_
  filter_upwards [cut_ae hA (h + k), cut_ae hA h, cut_ae hA k, Lp.coeFn_add h k,
    Lp.coeFn_add (cut A h) (cut A k)] with x a b c d e
  rw [e, Pi.add_apply, a, b, c]
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx, d]; rfl
  · simp [Set.indicator_of_notMem hx]

lemma cut_smul {A : Set X} (hA : MeasurableSet A) (c : ℂ) (h : X →₁[μ] ℂ) :
    cut A (c • h) = c • cut A h := by
  refine Lp.ext ?_
  filter_upwards [cut_ae hA (c • h), cut_ae hA h, Lp.coeFn_smul c h,
    Lp.coeFn_smul c (cut A h)] with x a b d e
  rw [e, Pi.smul_apply, a, b]
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, d]; rfl
  · simp [Set.indicator_of_notMem hx]

lemma cut_univ (h : X →₁[μ] ℂ) : cut Set.univ h = h := by
  refine Lp.ext ?_
  filter_upwards [cut_ae MeasurableSet.univ h] with x a
  simp [a]

lemma cut_sum_meas {ι : Type*} (s : Finset ι) (c : ι → ℂ) (A : ι → Set X)
    (hA : ∀ i, MeasurableSet (A i)) (h : X →₁[μ] ℂ) :
    ∀ᵐ x ∂μ, (∑ i ∈ s, c i • cut (A i) h) x = ∑ i ∈ s, c i * (A i).indicator h x := by
  have h1 := Lp.coeFn_finsetSum s (fun i => c i • cut (A i) h)
  have h2 : ∀ᵐ x ∂μ, ∀ i ∈ s, (c i • cut (A i) h) x = c i * (A i).indicator h x := by
    refine (Filter.eventually_all_finset s).2 fun i _ => ?_
    filter_upwards [Lp.coeFn_smul (c i) (cut (A i) h), cut_ae (hA i) h] with x a b
    rw [a, Pi.smul_apply, b]; rfl
  filter_upwards [h1, h2] with x a b
  rw [a, Finset.sum_apply]
  exact Finset.sum_congr rfl b

lemma norm_cut {A : Set X} (hA : MeasurableSet A) (h : X →₁[μ] ℂ) :
    ‖cut A h‖ = ∫ x, A.indicator (fun x => ‖h x‖) x ∂μ := by
  rw [L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [cut_ae hA h] with x a
  rw [a]; by_cases hx : x ∈ A <;> simp [hx]

/-- A finite measurable partition of `X`. -/
structure Part (X : Type*) [MeasurableSpace X] where
  ι : Type
  [fin : Fintype ι]
  set : ι → Set X
  meas : ∀ i, MeasurableSet (set i)
  disj : Pairwise (Function.onFun Disjoint set)
  cover : ∀ x, ∃ i, x ∈ set i

attribute [instance] Part.fin

namespace Part

lemma eq_of_mem (P : Part X) {x : X} {i j : P.ι} (hi : x ∈ P.set i) (hj : x ∈ P.set j) : i = j := by
  by_contra hne
  exact (P.disj hne).le_bot ⟨hi, hj⟩ |>.elim

lemma sum_indicator {E : Type*} [AddCommMonoid E] (P : Part X) (A : Set X) (h : X → E) (x : X) :
    ∑ j, (A ∩ P.set j).indicator h x = A.indicator h x := by
  obtain ⟨j₀, hj₀⟩ := P.cover x
  rw [Finset.sum_eq_single j₀]
  · by_cases hx : x ∈ A <;> simp [Set.indicator, hx, hj₀]
  · intro j _ hj
    have : x ∉ P.set j := fun hx => hj (P.eq_of_mem hx hj₀)
    simp [Set.indicator, this]
  · simp

/-- Common refinement. -/
def inf (P Q : Part X) : Part X where
  ι := P.ι × Q.ι
  set := fun ij => P.set ij.1 ∩ Q.set ij.2
  meas := fun ij => (P.meas _).inter (Q.meas _)
  disj := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨h1, h2⟩ ⟨h1', h2'⟩
    exact hne (Prod.ext (P.eq_of_mem h1 h1') (Q.eq_of_mem h2 h2'))
  cover := fun x => by
    obtain ⟨i, hi⟩ := P.cover x
    obtain ⟨j, hj⟩ := Q.cover x
    exact ⟨(i, j), hi, hj⟩

/-- The trivial partition. -/
def triv (X : Type*) [MeasurableSpace X] : Part X where
  ι := Unit
  set := fun _ => Set.univ
  meas := fun _ => MeasurableSet.univ
  disj := fun i j h => (h (Subsingleton.elim i j)).elim
  cover := fun x => ⟨(), Set.mem_univ x⟩

end Part

lemma cut_eq_sum_inter {A : Set X} (hA : MeasurableSet A) (Q : Part X) (h : X →₁[μ] ℂ) :
    cut A h = ∑ j, cut (A ∩ Q.set j) h := by
  refine Lp.ext ?_
  have := cut_sum_meas Finset.univ (fun _ => (1 : ℂ)) (fun j => A ∩ Q.set j)
    (fun j => hA.inter (Q.meas j)) h
  filter_upwards [cut_ae hA h, this] with x a b
  have e : ∀ j, ((1 : ℂ) • cut (A ∩ Q.set j) h) = cut (A ∩ Q.set j) h := fun j => one_smul _ _
  simp only [e] at b
  rw [a, b]
  simp only [one_mul]
  exact (Q.sum_indicator A h x).symm

lemma sum_norm_cut (P : Part X) (h : X →₁[μ] ℂ) : ∑ i, ‖cut (P.set i) h‖ = ‖h‖ := by
  simp_rw [norm_cut (P.meas _)]
  rw [← integral_finsetSum _ fun i _ =>
    ((L1.integrable_coeFn h).norm).indicator (P.meas i), L1.norm_eq_integral_norm]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have := P.sum_indicator Set.univ (fun x => ‖h x‖) x
  simpa using this

lemma norm_toC (g : X →₁[μ] ℝ) : ‖toC g‖ = ‖g‖ := by
  rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [toC_ae g] with x hx
  simp [hx]

lemma coe_sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℂ) (y : ι → X →₁[μ] ℂ) :
    ∀ᵐ x ∂μ, (∑ i ∈ s, c i • y i) x = ∑ i ∈ s, c i * y i x := by
  have h1 := Lp.coeFn_finsetSum s (fun i => c i • y i)
  have h2 : ∀ᵐ x ∂μ, ∀ i ∈ s, (c i • y i) x = c i * y i x := by
    refine (Filter.eventually_all_finset s).2 fun i _ => ?_
    filter_upwards [Lp.coeFn_smul (c i) (y i)] with x a
    rw [a]; rfl
  filter_upwards [h1, h2] with x a b
  rw [a, Finset.sum_apply]
  exact Finset.sum_congr rfl b

/-- Dominated convergence in `L¹`. -/
lemma tendsto_L1_of_dominated {E : Type*} [NormedAddCommGroup E] (u : ℕ → X →₁[μ] E)
    (v : X →₁[μ] E) (G : X → ℝ) (hG : Integrable G μ) (hb : ∀ n, ∀ᵐ x ∂μ, ‖u n x‖ ≤ G x)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (v x))) : Tendsto u atTop (𝓝 v) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [dist_eq_norm, L1.norm_eq_integral_norm]
  have hv : ∀ᵐ x ∂μ, ‖v x‖ ≤ G x := by
    filter_upwards [hl, ae_all_iff.mpr hb] with x h1 h2
    exact le_of_tendsto h1.norm (Eventually.of_forall h2)
  have key : Tendsto (fun n => ∫ x, ‖u n x - v x‖ ∂μ) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun n x => ‖u n x - v x‖) (f := fun _ => (0 : ℝ)) (fun x => G x + G x)
      (fun n => ((Lp.aestronglyMeasurable (u n)).sub (Lp.aestronglyMeasurable v)).norm)
      (hG.add hG) (fun n => by
        filter_upwards [hb n, hv] with x h1 h2
        calc ‖‖u n x - v x‖‖ = ‖u n x - v x‖ := norm_norm _
          _ ≤ ‖u n x‖ + ‖v x‖ := norm_sub_le _ _
          _ ≤ G x + G x := add_le_add h1 h2)
      (by
        filter_upwards [hl] with x h1
        simpa using (tendsto_iff_norm_sub_tendsto_zero.mp h1))
    simpa using this
  refine key.congr fun n => ?_
  refine (integral_congr_ae ?_).symm
  filter_upwards [Lp.coeFn_sub (u n) v] with x hx
  rw [hx]; rfl

section Modulus

variable (T : (X →₁[μ] ℂ) →ₗ[ℂ] (X →₁[μ] ℂ))

/-- Partition sum `∑ᵢ |T(1_{Aᵢ} g)|`. -/
noncomputable def psum (P : Part X) (g : X →₁[μ] ℝ) : X →₁[μ] ℝ :=
  ∑ i, absC (T (cut (P.set i) (toC g)))

/-- The set of all partition sums of `g`. -/
def Dset (g : X →₁[μ] ℝ) : Set (X →₁[μ] ℝ) := {w | ∃ P : Part X, w = psum T P g}

lemma psum_nonneg (P : Part X) (g : X →₁[μ] ℝ) : 0 ≤ psum T P g :=
  Finset.sum_nonneg fun _ _ => absC_nonneg _

lemma norm_psum_le (hT : ∀ f, ‖T f‖ ≤ ‖f‖) (P : Part X) (g : X →₁[μ] ℝ) :
    ‖psum T P g‖ ≤ ‖g‖ := by
  calc ‖psum T P g‖ ≤ ∑ i, ‖absC (T (cut (P.set i) (toC g)))‖ := norm_sum_le _ _
    _ = ∑ i, ‖T (cut (P.set i) (toC g))‖ := by simp only [norm_absC]
    _ ≤ ∑ i, ‖cut (P.set i) (toC g)‖ := Finset.sum_le_sum fun i _ => hT _
    _ = ‖toC g‖ := sum_norm_cut P _
    _ = ‖g‖ := norm_toC g

lemma psum_le_inf_left (P Q : Part X) (g : X →₁[μ] ℝ) : psum T P g ≤ psum T (P.inf Q) g := by
  unfold psum
  show _ ≤ ∑ ij : P.ι × Q.ι, _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := cut_eq_sum_inter (P.meas i) Q (toC g)
  rw [h1, map_sum]
  exact absC_finset_sum_le _ _

lemma psum_le_inf_right (P Q : Part X) (g : X →₁[μ] ℝ) : psum T Q g ≤ psum T (P.inf Q) g := by
  unfold psum
  show _ ≤ ∑ ij : P.ι × Q.ι, _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 := cut_eq_sum_inter (Q.meas j) P (toC g)
  rw [h1, map_sum]
  refine (absC_finset_sum_le _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  show _ = absC (T (cut (P.set i ∩ Q.set j) (toC g)))
  rw [Set.inter_comm]

lemma Dset_nonempty (g : X →₁[μ] ℝ) : (Dset T g).Nonempty := ⟨_, Part.triv X, rfl⟩

lemma Dset_directed (g : X →₁[μ] ℝ) : DirectedOn (· ≤ ·) (Dset T g) := by
  rintro _ ⟨P, rfl⟩ _ ⟨Q, rfl⟩
  exact ⟨_, ⟨P.inf Q, rfl⟩, psum_le_inf_left T P Q g, psum_le_inf_right T P Q g⟩

lemma exists_S (hT : ∀ f, ‖T f‖ ≤ ‖f‖) (g : X →₁[μ] ℝ) :
    ∃ s : X →₁[μ] ℝ, IsLUB (Dset T g) s ∧ ‖s‖ ≤ ‖g‖ ∧ ∃ e : ℕ → X →₁[μ] ℝ,
      (∀ n, e n ∈ Dset T g) ∧ Tendsto e atTop (𝓝 s) :=
  exists_isLUB_directed _ (Dset_nonempty T g) (by rintro _ ⟨P, rfl⟩; exact psum_nonneg T P g)
    (Dset_directed T g) ‖g‖ (by rintro _ ⟨P, rfl⟩; exact norm_psum_le T hT P g)

/-- The least upper bound `S g` of the partition sums. -/
noncomputable def S (hT : ∀ f, ‖T f‖ ≤ ‖f‖) (g : X →₁[μ] ℝ) : X →₁[μ] ℝ :=
  Classical.choose (exists_S T hT g)

variable {T} (hT : ∀ f, ‖T f‖ ≤ ‖f‖)

lemma S_isLUB (g : X →₁[μ] ℝ) : IsLUB (Dset T g) (S T hT g) :=
  (Classical.choose_spec (exists_S T hT g)).1

lemma norm_S_le (g : X →₁[μ] ℝ) : ‖S T hT g‖ ≤ ‖g‖ :=
  (Classical.choose_spec (exists_S T hT g)).2.1

lemma S_ae_le (g : X →₁[μ] ℝ) (b : X → ℝ) (h : ∀ w ∈ Dset T g, ∀ᵐ x ∂μ, w x ≤ b x) :
    ∀ᵐ x ∂μ, S T hT g x ≤ b x := by
  obtain ⟨e, he, ht⟩ := (Classical.choose_spec (exists_S T hT g)).2.2
  exact (isClosed_ae_le (μ := μ) b).mem_of_tendsto ht (Eventually.of_forall fun n => h _ (he n))

lemma psum_le_S (P : Part X) (g : X →₁[μ] ℝ) : psum T P g ≤ S T hT g :=
  (S_isLUB hT g).1 ⟨P, rfl⟩

lemma psum_ae (P : Part X) (g : X →₁[μ] ℝ) :
    psum T P g =ᵐ[μ] fun x => ∑ i, ‖(T (cut (P.set i) (toC g))) x‖ := by
  have h1 := Lp.coeFn_finsetSum Finset.univ (fun i => absC (T (cut (P.set i) (toC g))))
  have h2 : ∀ᵐ x ∂μ, ∀ i ∈ (Finset.univ : Finset P.ι),
      absC (T (cut (P.set i) (toC g))) x = ‖(T (cut (P.set i) (toC g))) x‖ :=
    (Filter.eventually_all_finset _).2 fun i _ => absC_ae _
  filter_upwards [h1, h2] with x a b
  rw [psum, a, Finset.sum_apply]
  exact Finset.sum_congr rfl b

/-- A countable family of unimodular phase vectors that detects `ℓ¹` norms. -/
lemma exists_countable_theta (ι : Type) [Fintype ι] :
    ∃ Θ : Set (ι → ℂ), Θ.Countable ∧ (∀ θ ∈ Θ, ∀ i, ‖θ i‖ = 1) ∧
      ∀ (a : ι → ℂ) (c : ℝ), (∀ θ ∈ Θ, ‖∑ i, θ i * a i‖ ≤ c) → ∑ i, ‖a i‖ ≤ c := by
  let U : Set (ι → ℂ) := {θ | ∀ i, ‖θ i‖ = 1}
  obtain ⟨s, hsc, hsd⟩ := TopologicalSpace.exists_countable_dense U
  refine ⟨Subtype.val '' s, hsc.image _, ?_, ?_⟩
  · rintro _ ⟨θ, -, rfl⟩ i; exact θ.2 i
  · intro a c hc
    let F : (ι → ℂ) → ℝ := fun θ => ‖∑ i, θ i * a i‖
    have hF : Continuous F := by fun_prop
    have hcl : IsClosed {u : U | F u ≤ c} := isClosed_le (hF.comp continuous_subtype_val) continuous_const
    have hsub : s ⊆ {u : U | F u ≤ c} := fun u hu => hc _ ⟨u, hu, rfl⟩
    have hall : ∀ u : U, F u ≤ c := by
      intro u
      have : u ∈ closure s := by rw [hsd.closure_eq]; trivial
      exact closure_minimal hsub hcl this
    let θ0 : ι → ℂ := fun i => if a i = 0 then 1 else (starRingEnd ℂ (a i)) / (‖a i‖ : ℂ)
    have hθ0 : θ0 ∈ U := by
      intro i
      by_cases h : a i = 0
      · simp [θ0, h]
      · simp [θ0, h]
    have hsum : ∑ i, θ0 i * a i = ((∑ i, ‖a i‖ : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : a i = 0
      · simp [θ0, h]
      · have hn : (‖a i‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
        simp only [θ0, h, ite_false]
        rw [div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff hn]
        ring
    have := hall ⟨θ0, hθ0⟩
    simp only [F] at this
    rw [hsum, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)]
      at this
    exact this

lemma ae_sum_norm_le {ι : Type} [Fintype ι] (y : ι → X →₁[μ] ℂ) (w : X → ℝ)
    (h : ∀ θ : ι → ℂ, (∀ i, ‖θ i‖ = 1) → ∀ᵐ x ∂μ, ‖(∑ i, θ i • y i) x‖ ≤ w x) :
    ∀ᵐ x ∂μ, ∑ i, ‖y i x‖ ≤ w x := by
  obtain ⟨Θ, hΘc, hΘ1, hΘ⟩ := exists_countable_theta ι
  have h1 : ∀ᵐ x ∂μ, ∀ θ ∈ Θ, ‖(∑ i, θ i • y i) x‖ ≤ w x ∧
      (∑ i, θ i • y i) x = ∑ i, θ i * y i x := by
    rw [ae_ball_iff hΘc]
    intro θ hθ
    filter_upwards [h θ (hΘ1 θ hθ), coe_sum_smul Finset.univ θ y] with x a b
    exact ⟨a, b⟩
  filter_upwards [h1] with x hx
  exact hΘ (fun i => y i x) (w x) fun θ hθ => by
    have := hx θ hθ
    rw [← this.2]; exact this.1

lemma simple_bound (g : X →₁[μ] ℝ) (P : Part X) (c : P.ι → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1) :
    ∀ᵐ x ∂μ, ‖(T (∑ i, c i • cut (P.set i) (toC g))) x‖ ≤ S T hT g x := by
  rw [map_sum]
  simp_rw [map_smul]
  have h1 := coe_sum_smul Finset.univ c (fun i => T (cut (P.set i) (toC g)))
  have h2 := psum_ae (T := T) P g
  have h3 : ∀ᵐ x ∂μ, psum T P g x ≤ S T hT g x := (Lp.coeFn_le _ _).mpr (psum_le_S hT P g)
  filter_upwards [h1, h2, h3] with x a b d
  rw [a]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (b ▸ d)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hc i)

/-- The partition of `X` into the level sets of a simple function. -/
noncomputable def Part.ofSimple (f : SimpleFunc X ℂ) : Part X where
  ι := f.range
  set := fun c => f ⁻¹' {c.1}
  meas := fun c => f.measurableSet_fiber c.1
  disj := fun c d hne => Set.disjoint_left.2 fun x hx hy => hne (Subtype.ext (hx.symm.trans hy))
  cover := fun x => ⟨⟨f x, f.mem_range_self x⟩, rfl⟩

lemma sum_ofSimple (f : SimpleFunc X ℂ) (F : X → ℂ) (x : X) :
    ∑ c : f.range, c.1 * (f ⁻¹' {c.1}).indicator F x = f x * F x := by
  rw [Finset.sum_eq_single (⟨f x, f.mem_range_self x⟩ : f.range)]
  · simp [Set.indicator]
  · intro c _ hc
    have : x ∉ f ⁻¹' {c.1} := fun hx => hc (Subtype.ext hx.symm)
    simp [Set.indicator, this]
  · simp

/-- Key estimate: `|T h| ≤ S g` whenever `|h| ≤ g`. -/
lemma Lbound (g : X →₁[μ] ℝ) (h : X →₁[μ] ℂ) (hh : ∀ᵐ x ∂μ, ‖h x‖ ≤ g x) :
    ∀ᵐ x ∂μ, ‖(T h) x‖ ≤ S T hT g x := by
  have hhm : Measurable (fun x => (h x : ℂ)) := (Lp.stronglyMeasurable h).measurable
  have hgm : Measurable (fun x => ((g x : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp (Lp.stronglyMeasurable g).measurable
  let φ0 : X → ℂ := fun x => h x / ((g x : ℝ) : ℂ)
  have hφ0m : Measurable φ0 := hhm.div hgm
  let φ : X → ℂ := fun x => if ‖φ0 x‖ ≤ 1 then φ0 x else 0
  have hφm : Measurable φ :=
    Measurable.ite (measurableSet_le hφ0m.norm measurable_const) hφ0m measurable_const
  have hφ1 : ∀ x, ‖φ x‖ ≤ 1 := by
    intro x; simp only [φ]; split_ifs with hx
    · exact hx
    · simp
  have hφh : ∀ᵐ x ∂μ, φ x * ((g x : ℝ) : ℂ) = h x := by
    filter_upwards [hh] with x hx
    by_cases hg0 : g x = 0
    · have : h x = 0 := by
        rw [hg0] at hx; exact norm_le_zero_iff.mp hx
      simp [hg0, this]
    · have hgpos : 0 < g x := lt_of_le_of_ne ((norm_nonneg _).trans hx) (Ne.symm hg0)
      have hle : ‖φ0 x‖ ≤ 1 := by
        simp only [φ0, norm_div, Complex.norm_real, Real.norm_of_nonneg hgpos.le]
        rw [div_le_one hgpos]; exact hx
      have e : φ x = h x / ((g x : ℝ) : ℂ) := if_pos hle
      have : ((g x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hg0
      rw [e]; field_simp
  let s : Set ℂ := Metric.closedBall 0 1
  have hs0 : (0 : ℂ) ∈ s := Metric.mem_closedBall_self zero_le_one
  let sf : ℕ → SimpleFunc X ℂ := fun n => SimpleFunc.approxOn φ hφm s 0 hs0 n
  have hsf1 : ∀ n x, ‖sf n x‖ ≤ 1 := by
    intro n x
    have := SimpleFunc.approxOn_mem hφm hs0 n x
    simpa [s] using this
  have hsflim : ∀ x, Tendsto (fun n => sf n x) atTop (𝓝 (φ x)) := by
    intro x
    refine SimpleFunc.tendsto_approxOn hφm hs0 ?_
    rw [Metric.isClosed_closedBall.closure_eq]
    simpa using hφ1 x
  let u : ℕ → X →₁[μ] ℂ := fun n =>
    ∑ c : (Part.ofSimple (sf n)).ι, c.1 • cut ((Part.ofSimple (sf n)).set c) (toC g)
  have hu : ∀ n, ∀ᵐ x ∂μ, (u n) x = sf n x * ((g x : ℝ) : ℂ) := by
    intro n
    filter_upwards [cut_sum_meas Finset.univ (fun c : (Part.ofSimple (sf n)).ι => c.1)
      (fun c => (Part.ofSimple (sf n)).set c) (fun c => (Part.ofSimple (sf n)).meas c) (toC g),
      toC_ae g] with x a b
    simp only [u]
    rw [a]
    have := sum_ofSimple (sf n) (toC g) x
    rw [show (∑ c : (Part.ofSimple (sf n)).ι, c.1 * ((Part.ofSimple (sf n)).set c).indicator
      (toC g) x) = _ from this, b]
  have hTu : ∀ n, ∀ᵐ x ∂μ, ‖(T (u n)) x‖ ≤ S T hT g x := fun n =>
    simple_bound hT g _ _ (fun c => by
      obtain ⟨y, hy⟩ := (SimpleFunc.mem_range).mp c.2
      rw [← hy]; exact hsf1 n y)
  have hconv : Tendsto u atTop (𝓝 h) := by
    refine tendsto_L1_of_dominated u h (fun x => ‖g x‖) (L1.integrable_coeFn g).norm ?_ ?_
    · intro n
      filter_upwards [hu n] with x hx
      rw [hx, norm_mul, Complex.norm_real]
      exact mul_le_of_le_one_left (norm_nonneg _) (hsf1 n x)
    · filter_upwards [hφh, ae_all_iff.mpr hu] with x hx hux
      have := (hsflim x).mul_const (((g x : ℝ) : ℂ))
      rw [hx] at this
      exact this.congr fun n => (hux n).symm
  have hTc : Continuous T := (LinearMap.mkContinuous T 1 (by simpa using hT)).continuous
  exact (isClosed_ae_norm_le (E := ℂ) (μ := μ) (fun x => S T hT g x)).mem_of_tendsto
    (hTc.tendsto h |>.comp hconv) (Eventually.of_forall hTu)

lemma sum_absC_le_of_ae {ι : Type*} (s : Finset ι) (y : ι → X →₁[μ] ℂ) (b : X →₁[μ] ℝ)
    (h : ∀ᵐ x ∂μ, ∑ i ∈ s, ‖y i x‖ ≤ b x) : ∑ i ∈ s, absC (y i) ≤ b := by
  rw [← Lp.coeFn_le]
  have h1 := Lp.coeFn_finsetSum s (fun i => absC (y i))
  have h2 : ∀ᵐ x ∂μ, ∀ i ∈ s, absC (y i) x = ‖y i x‖ :=
    (Filter.eventually_all_finset s).2 fun i _ => absC_ae _
  filter_upwards [h1, h2, h] with x a c d
  rw [a, Finset.sum_apply]
  exact (Finset.sum_congr rfl c).trans_le d

/-- The family bound: `∑ |T hᵢ| ≤ S g` whenever `∑ |hᵢ| ≤ g`. -/
lemma family_bound (g : X →₁[μ] ℝ) {ι : Type} [Fintype ι] (h : ι → X →₁[μ] ℂ)
    (hh : ∀ᵐ x ∂μ, ∑ i, ‖h i x‖ ≤ g x) : ∑ i, absC (T (h i)) ≤ S T hT g := by
  refine sum_absC_le_of_ae _ _ _ ?_
  refine ae_sum_norm_le (fun i => T (h i)) _ fun θ hθ => ?_
  have e : ∑ i, θ i • T (h i) = T (∑ i, θ i • h i) := by simp [map_sum, map_smul]
  rw [e]
  refine Lbound hT g _ ?_
  filter_upwards [hh, coe_sum_smul Finset.univ θ h] with x a b
  rw [b]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (le_of_eq ?_) a
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [norm_mul, hθ i, one_mul]

lemma S_nonneg (g : X →₁[μ] ℝ) : 0 ≤ S T hT g :=
  (psum_nonneg T (Part.triv X) g).trans (psum_le_S hT _ g)

lemma ae_sum_norm_cut (P : Part X) (g : X →₁[μ] ℝ) :
    ∀ᵐ x ∂μ, ∑ i, ‖(cut (P.set i) (toC g)) x‖ = |g x| := by
  have h1 : ∀ᵐ x ∂μ, ∀ i ∈ (Finset.univ : Finset P.ι),
      (cut (P.set i) (toC g)) x = (P.set i).indicator (toC g) x :=
    (Filter.eventually_all_finset _).2 fun i _ => cut_ae (P.meas i) _
  filter_upwards [h1, toC_ae g] with x a b
  have := P.sum_indicator Set.univ (fun x => ‖(toC g) x‖) x
  simp only [Set.univ_inter, Set.indicator_univ] at this
  calc ∑ i, ‖(cut (P.set i) (toC g)) x‖
      = ∑ i, ‖(P.set i).indicator (toC g) x‖ := Finset.sum_congr rfl fun i _ => by rw [a i (Finset.mem_univ i)]
    _ = ∑ i, (P.set i).indicator (fun x => ‖(toC g) x‖) x :=
        Finset.sum_congr rfl fun i _ => by by_cases hx : x ∈ P.set i <;> simp [hx]
    _ = ‖(toC g) x‖ := by simpa [Set.indicator] using this
    _ = |g x| := by rw [b]; simp

lemma S_add_ge (g₁ g₂ : X →₁[μ] ℝ) (h₁ : 0 ≤ g₁) (h₂ : 0 ≤ g₂) :
    S T hT g₁ + S T hT g₂ ≤ S T hT (g₁ + g₂) := by
  have key : ∀ P Q : Part X, psum T P g₁ + psum T Q g₂ ≤ S T hT (g₁ + g₂) := by
    intro P Q
    have := family_bound hT (g₁ + g₂) (ι := P.ι ⊕ Q.ι)
      (Sum.elim (fun i => cut (P.set i) (toC g₁)) (fun j => cut (Q.set j) (toC g₂))) (by
        filter_upwards [ae_sum_norm_cut P g₁, ae_sum_norm_cut Q g₂, Lp.coeFn_add g₁ g₂,
          (Lp.coeFn_nonneg g₁).mpr h₁, (Lp.coeFn_nonneg g₂).mpr h₂] with x a b c d e
        rw [Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [a, b, c, Pi.add_apply, abs_of_nonneg d, abs_of_nonneg e])
    simpa [Fintype.sum_sum_type, psum] using this
  have step1 : ∀ Q : Part X, S T hT g₁ + psum T Q g₂ ≤ S T hT (g₁ + g₂) := by
    intro Q
    have : S T hT g₁ ≤ S T hT (g₁ + g₂) - psum T Q g₂ :=
      (S_isLUB hT g₁).2 (by
        rintro _ ⟨P, rfl⟩
        exact le_sub_iff_add_le.mpr (key P Q))
    rw [add_comm]; exact le_sub_iff_add_le'.mp this
  have : S T hT g₂ ≤ S T hT (g₁ + g₂) - S T hT g₁ :=
    (S_isLUB hT g₂).2 (by
      rintro _ ⟨Q, rfl⟩
      rw [le_sub_iff_add_le']; exact step1 Q)
  rwa [le_sub_iff_add_le', ] at this

lemma S_add_le (g₁ g₂ : X →₁[μ] ℝ) : S T hT (g₁ + g₂) ≤ S T hT g₁ + S T hT g₂ := by
  refine (S_isLUB hT (g₁ + g₂)).2 ?_
  rintro _ ⟨P, rfl⟩
  have e : ∀ i, cut (P.set i) (toC (g₁ + g₂)) =
      cut (P.set i) (toC g₁) + cut (P.set i) (toC g₂) := fun i => by
    rw [map_add, cut_add (P.meas i)]
  unfold psum
  simp_rw [e, map_add]
  calc ∑ i, absC (T (cut (P.set i) (toC g₁)) + T (cut (P.set i) (toC g₂)))
      ≤ ∑ i, (absC (T (cut (P.set i) (toC g₁))) + absC (T (cut (P.set i) (toC g₂)))) :=
        Finset.sum_le_sum fun i _ => absC_add_le _ _
    _ = psum T P g₁ + psum T P g₂ := by rw [Finset.sum_add_distrib]; rfl
    _ ≤ S T hT g₁ + S T hT g₂ := add_le_add (psum_le_S hT P g₁) (psum_le_S hT P g₂)

lemma smul_le_smul_L1 {c : ℝ} (hc : 0 ≤ c) {a b : X →₁[μ] ℝ} (h : a ≤ b) : c • a ≤ c • b := by
  rw [← Lp.coeFn_le] at h ⊢
  filter_upwards [h, Lp.coeFn_smul c a, Lp.coeFn_smul c b] with x h1 h2 h3
  rw [h2, h3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left h1 hc

lemma psum_smul {c : ℝ} (hc : 0 ≤ c) (P : Part X) (g : X →₁[μ] ℝ) :
    psum T P (c • g) = c • psum T P g := by
  unfold psum
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : toC (c • g) = (c : ℂ) • toC g := by rw [map_smul]; exact (Complex.coe_smul c (toC g)).symm
  rw [e, cut_smul (P.meas i), map_smul, absC_smul hc]

lemma S_smul_le {c : ℝ} (hc : 0 ≤ c) (g : X →₁[μ] ℝ) : S T hT (c • g) ≤ c • S T hT g := by
  refine (S_isLUB hT (c • g)).2 ?_
  rintro _ ⟨P, rfl⟩
  rw [psum_smul hc]
  exact smul_le_smul_L1 hc (psum_le_S hT P g)

lemma S_smul_ge {c : ℝ} (hc : 0 ≤ c) (g : X →₁[μ] ℝ) : c • S T hT g ≤ S T hT (c • g) := by
  rcases hc.eq_or_lt with rfl | hpos
  · rw [zero_smul]; exact S_nonneg hT _
  · have h1 : S T hT g ≤ c⁻¹ • S T hT (c • g) := by
      refine (S_isLUB hT g).2 ?_
      rintro _ ⟨P, rfl⟩
      have : psum T P g = c⁻¹ • psum T P (c • g) := by
        rw [psum_smul hc, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
      rw [this]
      exact smul_le_smul_L1 (inv_nonneg.mpr hc) (psum_le_S hT P (c • g))
    have := smul_le_smul_L1 hc h1
    rwa [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul] at this

lemma S_smul {c : ℝ} (hc : 0 ≤ c) (g : X →₁[μ] ℝ) : S T hT (c • g) = c • S T hT g :=
  le_antisymm (S_smul_le hT hc g) (S_smul_ge hT hc g)

lemma S_zero : S T hT (0 : X →₁[μ] ℝ) = 0 := by
  have := S_smul hT (le_refl (0 : ℝ)) (0 : X →₁[μ] ℝ)
  simpa using this

lemma S_add (g₁ g₂ : X →₁[μ] ℝ) (h₁ : 0 ≤ g₁) (h₂ : 0 ≤ g₂) :
    S T hT (g₁ + g₂) = S T hT g₁ + S T hT g₂ :=
  le_antisymm (S_add_le hT g₁ g₂) (S_add_ge hT g₁ g₂ h₁ h₂)

lemma ae_norm_theta_cut_le (P : Part X) (θ : P.ι → ℂ) (hθ : ∀ i, ‖θ i‖ = 1) (F : X →₁[μ] ℂ) :
    ∀ᵐ x ∂μ, ‖(∑ i, θ i • cut (P.set i) F) x‖ ≤ ‖F x‖ := by
  filter_upwards [cut_sum_meas Finset.univ θ P.set P.meas F] with x a
  rw [a]
  refine (norm_sum_le _ _).trans ?_
  have h2 : ∑ i, ‖θ i * (P.set i).indicator F x‖ = ∑ i, (P.set i).indicator (fun x => ‖F x‖) x := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hx : x ∈ P.set i <;> simp [hx, hθ i]
  rw [h2]
  have h3 := P.sum_indicator Set.univ (fun x => ‖F x‖) x
  simp only [Set.univ_inter, Set.indicator_univ] at h3
  exact h3.le

lemma S_eLpNorm_top_le (hTinf : ∀ f : X →₁[μ] ℂ, eLpNorm (T f) ∞ μ ≤ eLpNorm f ∞ μ)
    (g : X →₁[μ] ℝ) (hg : 0 ≤ g) : eLpNorm (S T hT g) ∞ μ ≤ eLpNorm g ∞ μ := by
  set E : ENNReal := eLpNorm g ∞ μ with hE
  by_cases hEtop : E = ⊤
  · rw [hEtop]; exact le_top
  have hnorm : ∀ᵐ x ∂μ, ‖(toC g) x‖ = ‖g x‖ := by
    filter_upwards [toC_ae g] with x hx; simp [hx]
  have hEc : eLpNorm (toC g) ∞ μ = E :=
    eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) hnorm
  set c : ℝ := E.toReal with hc
  have hS : ∀ᵐ x ∂μ, S T hT g x ≤ c := by
    refine S_ae_le hT g (fun _ => c) ?_
    rintro _ ⟨P, rfl⟩
    have hsum : ∀ᵐ x ∂μ, ∑ i, ‖(T (cut (P.set i) (toC g))) x‖ ≤ c := by
      refine ae_sum_norm_le (fun i => T (cut (P.set i) (toC g))) (fun _ => c) fun θ hθ => ?_
      have e : ∑ i, θ i • T (cut (P.set i) (toC g)) = T (∑ i, θ i • cut (P.set i) (toC g)) := by
        simp [map_sum, map_smul]
      rw [e]
      generalize hH : (∑ i, θ i • cut (P.set i) (toC g) : X →₁[μ] ℂ) = H
      have hHae : ∀ᵐ x ∂μ, ‖H x‖ ≤ ‖(toC g) x‖ := hH ▸ ae_norm_theta_cut_le P θ hθ _
      have h1 : eLpNorm (⇑H) ∞ μ ≤ E := by
        rw [← hEc]
        exact eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hHae
      have h2 := (hTinf H).trans h1
      filter_upwards [eNorm_ae_le_eLpNormEssSup (f := ⇑(T H)) (μ := μ)] with x hx
      have h3 : ‖(T H) x‖ₑ ≤ E := by
        refine hx.trans ?_
        rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]; exact h2
      rw [← ofReal_norm, ← ENNReal.ofReal_toReal hEtop] at h3
      exact (ENNReal.ofReal_le_ofReal_iff (ENNReal.toReal_nonneg)).mp h3
    filter_upwards [psum_ae (T := T) P g, hsum] with x a b
    rw [a]; exact b
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  filter_upwards [hS, (Lp.coeFn_nonneg _).mpr (S_nonneg hT g)] with x h1 h2
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal hEtop]
  exact ENNReal.ofReal_le_ofReal (by rwa [Real.norm_of_nonneg h2])

/-! ### Extension to signed functions -/

/-- The linear modulus `|T|` on real `L¹`: `|T| g = S g⁺ - S g⁻`. -/
noncomputable def Mfun (g : X →₁[μ] ℝ) : X →₁[μ] ℝ := S T hT g⁺ - S T hT g⁻

lemma smul_nonneg_L1 {c : ℝ} (hc : 0 ≤ c) {a : X →₁[μ] ℝ} (ha : 0 ≤ a) : 0 ≤ c • a := by
  have := smul_le_smul_L1 hc ha
  rwa [smul_zero] at this

lemma Mfun_sub (a b : X →₁[μ] ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Mfun hT (a - b) = S T hT a - S T hT b := by
  have h1 : (a - b)⁺ + b = a + (a - b)⁻ := by
    have := posPart_sub_negPart (a - b)
    rw [sub_eq_iff_eq_add] at this
    rw [this]; abel
  have h2 := congrArg (S T hT) h1
  rw [S_add hT _ _ (posPart_nonneg _) hb, S_add hT _ _ ha (negPart_nonneg _)] at h2
  unfold Mfun
  rw [sub_eq_sub_iff_add_eq_add]
  exact h2

lemma Mfun_of_nonneg (g : X →₁[μ] ℝ) (hg : 0 ≤ g) : Mfun hT g = S T hT g := by
  unfold Mfun
  rw [posPart_eq_self.mpr hg, negPart_eq_zero.mpr hg, S_zero, sub_zero]

lemma Mfun_add (g k : X →₁[μ] ℝ) : Mfun hT (g + k) = Mfun hT g + Mfun hT k := by
  have e : g + k = (g⁺ + k⁺) - (g⁻ + k⁻) := by
    have h1 := posPart_sub_negPart g
    have h2 := posPart_sub_negPart k
    calc g + k = (g⁺ - g⁻) + (k⁺ - k⁻) := by rw [h1, h2]
      _ = _ := by abel
  rw [e, Mfun_sub hT _ _ (add_nonneg (posPart_nonneg _) (posPart_nonneg _))
    (add_nonneg (negPart_nonneg _) (negPart_nonneg _)),
    S_add hT _ _ (posPart_nonneg _) (posPart_nonneg _),
    S_add hT _ _ (negPart_nonneg _) (negPart_nonneg _)]
  unfold Mfun
  abel

lemma Mfun_smul (c : ℝ) (g : X →₁[μ] ℝ) : Mfun hT (c • g) = c • Mfun hT g := by
  have hg := posPart_sub_negPart g
  rcases le_total 0 c with hc | hc
  · have e : c • g = c • g⁺ - c • g⁻ := by rw [← smul_sub, hg]
    rw [e, Mfun_sub hT _ _ (smul_nonneg_L1 hc (posPart_nonneg _))
      (smul_nonneg_L1 hc (negPart_nonneg _)), S_smul hT hc, S_smul hT hc]
    unfold Mfun
    rw [smul_sub]
  · have hc' : 0 ≤ -c := neg_nonneg.mpr hc
    have e : c • g = (-c) • g⁻ - (-c) • g⁺ := by
      have : (-c) • (g⁻ - g⁺) = c • g := by rw [neg_smul, ← smul_neg, neg_sub, hg]
      rw [← smul_sub]; exact this.symm
    rw [e, Mfun_sub hT _ _ (smul_nonneg_L1 hc' (negPart_nonneg _))
      (smul_nonneg_L1 hc' (posPart_nonneg _)), S_smul hT hc', S_smul hT hc']
    unfold Mfun
    rw [← smul_sub, neg_smul, ← smul_neg, neg_sub]

lemma norm_add_of_nonneg {a b : X →₁[μ] ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖a + b‖ = ‖a‖ + ‖b‖ := by
  rw [norm_eq_integral_of_nonneg (add_nonneg ha hb), norm_eq_integral_of_nonneg ha,
    norm_eq_integral_of_nonneg hb, ← integral_add (L1.integrable_coeFn _) (L1.integrable_coeFn _)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add a b] with x hx
  exact hx

lemma norm_pos_add_neg (g : X →₁[μ] ℝ) : ‖g⁺‖ + ‖g⁻‖ = ‖g‖ := by
  rw [← norm_add_of_nonneg (posPart_nonneg _) (negPart_nonneg _), posPart_add_negPart,
    norm_abs_eq_norm]

lemma norm_Mfun_le (g : X →₁[μ] ℝ) : ‖Mfun hT g‖ ≤ ‖g‖ := by
  unfold Mfun
  calc ‖S T hT g⁺ - S T hT g⁻‖ ≤ ‖S T hT g⁺‖ + ‖S T hT g⁻‖ := norm_sub_le _ _
    _ ≤ ‖g⁺‖ + ‖g⁻‖ := add_le_add (norm_S_le hT _) (norm_S_le hT _)
    _ = ‖g‖ := norm_pos_add_neg g

lemma eLpNorm_posPart_le (g : X →₁[μ] ℝ) : eLpNorm (⇑(g⁺)) ∞ μ ≤ eLpNorm (⇑g) ∞ μ := by
  refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
  rw [posPart_def]
  filter_upwards [Lp.coeFn_sup g 0, Lp.coeFn_zero ℝ 1 μ] with x h1 h2
  rw [h1, Pi.sup_apply, h2, Pi.zero_apply]
  simp only [Real.norm_eq_abs]
  rcases le_total (g x) 0 with h | h
  · rw [sup_of_le_right h]; simp
  · rw [sup_of_le_left h]

lemma eLpNorm_negPart_le (g : X →₁[μ] ℝ) : eLpNorm (⇑(g⁻)) ∞ μ ≤ eLpNorm (⇑g) ∞ μ := by
  refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
  rw [negPart_def]
  filter_upwards [Lp.coeFn_sup (-g) 0, Lp.coeFn_zero ℝ 1 μ, Lp.coeFn_neg g] with x h1 h2 h3
  rw [h1, Pi.sup_apply, h2, h3, Pi.zero_apply, Pi.neg_apply]
  simp only [Real.norm_eq_abs]
  rcases le_total (-g x) 0 with h | h
  · rw [sup_of_le_right h]; simp
  · rw [sup_of_le_left h, abs_neg]

lemma eLpNorm_Mfun_le (hTinf : ∀ f : X →₁[μ] ℂ, eLpNorm (T f) ∞ μ ≤ eLpNorm f ∞ μ)
    (g : X →₁[μ] ℝ) : eLpNorm (⇑(Mfun hT g)) ∞ μ ≤ eLpNorm (⇑g) ∞ μ := by
  set E := eLpNorm (⇑g) ∞ μ
  have hA : eLpNorm (⇑(S T hT g⁺)) ∞ μ ≤ E :=
    (S_eLpNorm_top_le hT hTinf _ (posPart_nonneg _)).trans (eLpNorm_posPart_le g)
  have hB : eLpNorm (⇑(S T hT g⁻)) ∞ μ ≤ E :=
    (S_eLpNorm_top_le hT hTinf _ (negPart_nonneg _)).trans (eLpNorm_negPart_le g)
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  have hA' := eNorm_ae_le_eLpNormEssSup (f := ⇑(S T hT g⁺)) (μ := μ)
  have hB' := eNorm_ae_le_eLpNormEssSup (f := ⇑(S T hT g⁻)) (μ := μ)
  rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable _)] at hA' hB'
  filter_upwards [hA', hB', Lp.coeFn_sub (S T hT g⁺) (S T hT g⁻),
    (Lp.coeFn_nonneg _).mpr (S_nonneg hT g⁺), (Lp.coeFn_nonneg _).mpr (S_nonneg hT g⁻)]
    with x h1 h2 h3 h4 h5
  unfold Mfun
  rw [h3, Pi.sub_apply, ← ofReal_norm]
  simp only [Pi.zero_apply] at h4 h5
  rw [← ofReal_norm, Real.norm_of_nonneg h4] at h1
  rw [← ofReal_norm, Real.norm_of_nonneg h5] at h2
  have : ‖S T hT g⁺ x - S T hT g⁻ x‖ ≤ max (S T hT g⁺ x) (S T hT g⁻ x) := by
    rw [Real.norm_eq_abs]
    rcases le_total (S T hT g⁺ x) (S T hT g⁻ x) with h | h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
      exact (sub_le_self _ h4).trans (le_max_right _ _)
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact (sub_le_self _ h5).trans (le_max_left _ _)
  calc ENNReal.ofReal ‖S T hT g⁺ x - S T hT g⁻ x‖
      ≤ ENNReal.ofReal (max (S T hT g⁺ x) (S T hT g⁻ x)) := ENNReal.ofReal_le_ofReal this
    _ ≤ E := by
        rw [ENNReal.ofReal_max]
        exact max_le (h1.trans hA) (h2.trans hB)

end Modulus

/-- **Lemma DS1.** Let `T` be a ℂ-linear operator on complex `L¹(X, μ)` with `‖T f‖₁ ≤ ‖f‖₁` and
`‖T f‖_∞ ≤ ‖f‖_∞` for all `f` (the latter read in `ℝ≥0∞`, so it only constrains `f ∈ L¹ ∩ L^∞`).
Then there is a positive ℝ-linear `M = |T|` on real `L¹(X, μ)` with
* `|T f| ≤ M g` a.e. whenever `|f| ≤ g` a.e. (in particular `|T f| ≤ M |f|`);
* `‖M g‖₁ ≤ ‖g‖₁`;
* `‖M g‖_∞ ≤ ‖g‖_∞`.
No σ-finiteness is needed for this construction (the partition sums have an `L¹` least upper
bound by `exists_isLUB_directed`). -/
theorem exists_linear_modulus (T : (X →₁[μ] ℂ) →ₗ[ℂ] (X →₁[μ] ℂ))
    (hT1 : ∀ f, ‖T f‖ ≤ ‖f‖) (hTinf : ∀ f, eLpNorm (T f) ∞ μ ≤ eLpNorm f ∞ μ) :
    ∃ M : (X →₁[μ] ℝ) →ₗ[ℝ] (X →₁[μ] ℝ),
      (∀ g, 0 ≤ g → 0 ≤ M g) ∧
      (∀ (f : X →₁[μ] ℂ) (g : X →₁[μ] ℝ), (∀ᵐ x ∂μ, ‖f x‖ ≤ g x) →
        ∀ᵐ x ∂μ, ‖(T f) x‖ ≤ M g x) ∧
      (∀ f, absC (T f) ≤ M (absC f)) ∧
      (∀ g, ‖M g‖ ≤ ‖g‖) ∧
      (∀ g, eLpNorm (M g) ∞ μ ≤ eLpNorm g ∞ μ) := by
  let M : (X →₁[μ] ℝ) →ₗ[ℝ] (X →₁[μ] ℝ) :=
    { toFun := Mfun hT1
      map_add' := Mfun_add hT1
      map_smul' := fun c g => Mfun_smul hT1 c g }
  have hM : ∀ g, M g = Mfun hT1 g := fun g => rfl
  have key : ∀ (f : X →₁[μ] ℂ) (g : X →₁[μ] ℝ), (∀ᵐ x ∂μ, ‖f x‖ ≤ g x) →
      ∀ᵐ x ∂μ, ‖(T f) x‖ ≤ M g x := by
    intro f g hfg
    have hg : 0 ≤ g := by
      rw [← Lp.coeFn_nonneg]
      filter_upwards [hfg] with x hx
      exact (norm_nonneg _).trans hx
    rw [hM, Mfun_of_nonneg hT1 g hg]
    exact Lbound hT1 g f hfg
  refine ⟨M, fun g hg => ?_, key, fun f => ?_, fun g => norm_Mfun_le hT1 g,
    fun g => eLpNorm_Mfun_le hT1 hTinf g⟩
  · rw [hM, Mfun_of_nonneg hT1 g hg]; exact S_nonneg hT1 g
  · rw [← Lp.coeFn_le]
    filter_upwards [absC_ae (T f), key f (absC f) (by
      filter_upwards [absC_ae f] with x hx; rw [hx])] with x h1 h2
    rw [h1]; exact h2

end TuriMath.DunfordSchwartz.Lemmas
