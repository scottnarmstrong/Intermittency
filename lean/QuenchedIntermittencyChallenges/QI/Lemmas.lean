module
public import QuenchedIntermittencyChallenges.Shared.Vocabulary
public import QuenchedIntermittencyChallenges.QI.Vocabulary
public import QuenchedIntermittencyChallenges.Bridge.Cells
public import QuenchedIntermittencyChallenges.Bridge.AN
public import QuenchedIntermittency.Frozen.Defs.spatialAvg
public import QuenchedIntermittency.Frozen.Defs.inviscidSpatialAvg
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import QuenchedIntermittency.Frozen.Defs.IsDissipationExponent
public import SpontaneousStochasticity.Frozen.Defs.MemLocalSobolev
public import QuenchedIntermittency.Frozen.Defs.IsCentralNinthLimit
import QuenchedIntermittency.Frozen.hasPropertyAN_of_gaussian
import QuenchedIntermittency.Frozen.hasPropertyAN_of_gaussian_add
import QuenchedIntermittency.Frozen.hasPropertyAN_of_atomless_weights
/-! # Correspondence lemmas for the quenched intermittency results -/
public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.Elementwise Distributions

namespace IntermittencyChallenge.QI.Lemmas
noncomputable section

open Bridge
open Algsuperdiff.Frozen.Assumptions (ShellField)
open Algsuperdiff.Section3 (ABKModel)

variable {d : ℕ} {P : Measure (Env d)} {γ cstar ν : ℝ}

theorem blockLength_nonneg {κ : ℝ} (hκ : 0 ≤ κ) : 0 ≤ (blockLength κ γ : ℝ) := by
  exact_mod_cast (Int.ceil_nonneg (mul_nonneg hκ (abs_nonneg (Real.logb 3 γ))))

theorem fin_dim (hd : 2 ≤ d) : NeZero d := ⟨by omega⟩

theorem unit_exists (hd : 2 ≤ d) : ∃ ξ : Vec d, vnorm ξ = 1 := by
  let := fin_dim hd
  refine ⟨Pi.single 0 1, ?_⟩
  simp [vnorm]

theorem cube_subset_scale {m n : ℤ} (h : n ≤ m) : cube (0 : Vec d) n ⊆ cube 0 m := by
  intro x hx i
  exact (hx i).trans_le (div_le_div_of_nonneg_right
    (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) h) (by norm_num))

theorem scale_le_of_subset (hd : 2 ≤ d) {x : Vec d} {n m : ℤ}
    (h : cube x n ⊆ cube 0 m) : n ≤ m := by
  let := fin_dim hd
  by_contra! hnm
  let a : ℝ := (3 : ℝ) ^ m / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a < (3 : ℝ) ^ n / 2 :=
    div_lt_div_of_pos_right (zpow_lt_zpow_right₀ (by norm_num) hnm) (by norm_num)
  have hc (t : ℝ) (ht : |t| = a) : Function.update x 0 (x 0 + t) ∈ cube x n := by
    intro i
    by_cases hi : i = 0
    · subst i
      simpa [Function.update_self, add_sub_cancel_left, ht] using hab
    · simp [Function.update_of_ne hi, show 0 < (3 : ℝ) ^ n / 2 by positivity]
  have hp := h (hc a (abs_of_pos ha)) (0 : Fin d)
  have hn := h (hc (-a) (by rw [abs_neg, abs_of_pos ha])) (0 : Fin d)
  simp only [Function.update_self, Pi.zero_apply, sub_zero, abs_lt] at hp hn
  dsimp [a] at hp hn
  linarith [hp.2, hn.1]

theorem subcell_subset {z y : Fin d → ℤ} {n k : ℤ} (h : n ≤ k)
    (hz : latticePt n z ∈ cube (latticePt k y) k) :
    cube (latticePt n z) n ⊆ cube (latticePt k y) k := by
  have hp : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  have hk : (3 : ℝ) ^ k = (3 : ℝ) ^ n * (3 : ℕ) ^ (k - n).toNat := by
    change (3 : ℝ) ^ k = (3 : ℝ) ^ n * (3 : ℝ) ^ (k - n).toNat
    rw [← zpow_natCast (3 : ℝ), Int.toNat_of_nonneg (by omega), ← zpow_add₀ (by norm_num)]
    congr 1
    omega
  intro w hw i
  have hw := hw i
  have hc := hz i
  let j : ℤ := z i - (3 : ℤ) ^ (k - n).toNat * y i
  have hdiff : latticePt n z i - latticePt k y i = (3 : ℝ) ^ n * (j : ℝ) := by
    simp [latticePt, hk, j, mul_sub, mul_assoc]
  rw [hdiff, abs_mul, abs_of_pos hp, hk] at hc
  have hsmall : 2 * |j| < (3 : ℤ) ^ (k - n).toNat := by
    have hreal : (2 : ℝ) * |(j : ℝ)| < (3 : ℝ) ^ (k - n).toNat := by
      apply lt_of_mul_lt_mul_left _ hp.le
      linarith
    exact_mod_cast hreal
  have hreal : (2 : ℝ) * |(j : ℝ)| + 1 ≤ (3 : ℝ) ^ (k - n).toNat := by
    exact_mod_cast (show 2 * |j| + 1 ≤ (3 : ℤ) ^ (k - n).toNat by omega)
  have hbound : |latticePt n z i - latticePt k y i| + (3 : ℝ) ^ n / 2 ≤ (3 : ℝ) ^ k / 2 := by
    rw [hdiff, abs_mul, abs_of_pos hp, hk]
    nlinarith [mul_le_mul_of_nonneg_left hreal hp.le]
  calc
    |w i - latticePt k y i| ≤ |w i - latticePt n z i| + |latticePt n z i - latticePt k y i| := by
      convert abs_add_le (w i - latticePt n z i) (latticePt n z i - latticePt k y i) using 2
      ring
    _ < (3 : ℝ) ^ k / 2 := by linarith

theorem avg_eq (S : Set (Fin d → ℤ)) (f : (Fin d → ℤ) → ℝ) :
    avg S f = AnomalousScaling.cellAvg S (fun z ↦ f z) := by
  rw [avg, AnomalousScaling.cellAvg, Nat.card_coe_set_eq, finsum_set_coe_eq_finsum_mem]

theorem ae_spatialAvg (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hc : 0 < cstar)
    (hν : 0 < ν) (hP : IsShellModel P γ cstar) :
    ∀ᵐ ω ∂P, ∀ (p : ℝ) (m n : ℤ) (hl : n + 2 ≤ m) (ξ : Vec d),
      spatialAvg ν p m n ξ ω = QuenchedIntermittency.spatialAvg
        (toModel hd hγ hc hν hP) p m n hl ξ (envEquiv ω) := by
  let := fin_dim hd
  filter_upwards [ae_cellMatrix hd hγ hc hν hP] with ω hω p m n hl ξ
  unfold spatialAvg QuenchedIntermittency.spatialAvg
  rw [avg_eq, cells_eq]
  unfold AnomalousScaling.cellAvg
  congr 1
  apply finsum_congr
  intro z
  dsimp only
  have hz : latticePt n (z : Fin d → ℤ) ∈ cube (latticePt (m - 2) 0) (m - 2) := by
    have hzero : latticePt (d := d) (m - 2) 0 = 0 := by ext i; simp [latticePt]
    rw [hzero]
    exact Eq.mpr (congrArg (fun S : Set (Fin d → ℤ) ↦ (z : Fin d → ℤ) ∈ S)
      (cells_eq n (m - 2))) z.2
  have hQ : cube (latticePt n z) n ⊆ cube (0 : Vec d) m := by
    have hzero : latticePt (d := d) (m - 2) 0 = 0 := by ext i; simp [latticePt]
    have h := subcell_subset (by omega : n ≤ m - 2) hz
    rw [hzero] at h
    exact h.trans (cube_subset_scale (by omega))
  rw [hω m _ hQ, cube_eq]
  rfl

theorem ae_inviscidSolution [NeZero d] (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hc : 0 < cstar)
    (hν : 0 < ν) (hP : IsShellModel P γ cstar)
    (hA : ∀ᵐ ω ∂(toModel hd hγ hc hν hP).P.toMeasure,
      ∀ (m : ℤ) (ξ : Vec d), ∃! u, IntermittentField.IsInviscidLimit m ξ ω u) :
    ∀ᵐ ω ∂P, ∀ (m : ℤ) (ξ : Vec d),
      inviscidSolution m ξ ω = IntermittentField.inviscidSolution m ξ (envEquiv ω) := by
  filter_upwards [ae_isInviscidLimit_iff hd hγ hc hP, ae_of_lib hd hγ hc hν hP hA]
    with ω hω hAω m ξ
  have hex := hAω m ξ
  have hε : IsInviscidLimit m ξ ω (inviscidSolution m ξ ω) :=
    Classical.epsilon_spec ⟨Classical.choose hex, (hω m ξ _).2 (Classical.choose_spec hex).1⟩
  rw [IntermittentField.inviscidSolution, dite_eq_left hex]
  exact (Classical.choose_spec hex).2 _ ((hω m ξ _).1 hε)

theorem ae_inviscidSpatialAvg [NeZero d]
    (hB : ∀ᵐ ω ∂P, ∀ (m n : ℤ) (c : Vec d),
      inviscidCellMatrix m c n ω = IntermittentField.inviscidCellMatrix m c n (envEquiv ω)) :
    ∀ᵐ ω ∂P, ∀ (p : ℝ) (m n : ℤ) (hl : n + 2 ≤ m) (ξ : Vec d),
      inviscidSpatialAvg p m n ξ ω = QuenchedIntermittency.inviscidSpatialAvg p m n hl ξ (envEquiv ω) := by
  filter_upwards [hB] with ω hω p m n hl ξ
  unfold inviscidSpatialAvg QuenchedIntermittency.inviscidSpatialAvg
  rw [avg_eq, cells_eq]
  unfold AnomalousScaling.cellAvg
  congr 1
  apply finsum_congr
  intro z
  dsimp only
  rw [hω]
  rfl

theorem inviscidStructureFn_eq [NeZero d] (M : ABKModel d)
    (hmap : M.P.toMeasure = P.map envEquiv)
    (hB : ∀ᵐ ω ∂P, ∀ (m n : ℤ) (c : Vec d),
      inviscidCellMatrix m c n ω = IntermittentField.inviscidCellMatrix m c n (envEquiv ω))
    (e' : Vec d) (p : ℝ) (N : ℤ) (hN : 2 ≤ N) :
    inviscidStructureFn P e' p N = IntermittentField.inviscidStructureFn M e' p N hN := by
  unfold inviscidStructureFn IntermittentField.inviscidStructureFn
  rw [hmap, lintegral_map_equiv]
  apply lintegral_congr_ae
  filter_upwards [hB] with ω hω
  rw [avg_eq, cells_eq]
  congr 1
  unfold AnomalousScaling.cellAvg
  congr 1
  apply finsum_congr
  intro z
  dsimp only
  rw [hω]
  rfl

theorem memLocalSobolev_iff (s : ℝ) (U : TopologicalSpace.Opens (Vec d)) (u : Vec d → ℝ) :
    MemLocalSobolev s U u ↔ SpontaneousStochasticity.MemLocalSobolev s U u := by
  constructor
  · intro h ζ
    obtain ⟨v, w, h₁, h₂⟩ := h ζ
    exact ⟨‖w‖, v, w, h₁, h₂, le_rfl⟩
  · intro h ζ
    obtain ⟨_, v, w, h₁, h₂, _⟩ := h ζ
    exact ⟨v, w, h₁, h₂⟩

theorem lib_inviscidExponent_iff [NeZero d] (M : ABKModel d)
    (hmap : M.P.toMeasure = P.map envEquiv)
    (hB : ∀ᵐ ω ∂P, ∀ (m n : ℤ) (c : Vec d),
      inviscidCellMatrix m c n ω = IntermittentField.inviscidCellMatrix m c n (envEquiv ω))
    (p x : ℝ) :
    IsInviscidExponent P p x ↔ QuenchedIntermittency.IsInviscidExponent M p x := by
  unfold IsInviscidExponent QuenchedIntermittency.IsInviscidExponent
  refine forall_congr' fun e' ↦ imp_congr_right fun _ ↦ ?_
  rw [← tendsto_add_atTop_iff_nat 2]
  have he (k : ℕ) : inviscidStructureFn P e' p ((k : ℤ) + 2) =
      IntermittentField.inviscidStructureFn M e' p ((k : ℤ) + 2) (by omega) :=
    inviscidStructureFn_eq M hmap hB e' p _ (by omega)
  simp only [Nat.cast_add, Nat.cast_ofNat, he]

theorem lib_dissipationExponent_iff (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 4)
    (hc : 0 < cstar) (hν : 0 < ν) (hP : IsShellModel P γ cstar) (q x : ℝ) :
    IsDissipationExponent P q x ↔
      QuenchedIntermittency.IsDissipationExponent (toModel hd hγ hc hν hP) q x := by
  have step (μ : Env d → VectorMeasure (Vec d) (Mat d)) :
      Tendsto (fun N : ℕ ↦ logRate N (dissipationMoment P μ q N)) atTop (𝓝 (x : EReal)) ↔
        Tendsto (fun k : ℕ ↦ logRate ((k : ℝ) + 2) (IntermittentField.dissipationMoment
          (toModel hd hγ hc hν hP) (fun ω ↦ μ (envEquiv.symm ω)) q ((k : ℤ) + 2) (by omega)))
          atTop (𝓝 (x : EReal)) := by
    rw [← tendsto_add_atTop_iff_nat 2]
    have he (k : ℕ) : dissipationMoment P μ q ((k : ℤ) + 2) = IntermittentField.dissipationMoment
        (toModel hd hγ hc hν hP) (fun ω ↦ μ (envEquiv.symm ω)) q ((k : ℤ) + 2) (by omega) :=
      dissipationMoment_eq hd hγ hc hν hP μ q _ (by omega)
    simp only [Nat.cast_add, Nat.cast_ofNat, he]
  constructor
  · intro h μ hμ
    have he : (fun ω ↦ μ (envEquiv (envEquiv.symm ω))) = μ := by
      funext ω
      rw [MeasurableEquiv.apply_symm_apply]
    have hm := (isEnergyMeasure_iff hd hγ hc hν hP 0 (μ ∘ envEquiv)).2 (he.symm ▸ hμ)
    have hh := (step (μ ∘ envEquiv)).1 (h _ hm)
    change Tendsto (fun k : ℕ ↦ logRate ((k : ℝ) + 2)
      (IntermittentField.dissipationMoment (toModel hd hγ hc hν hP) μ q ((k : ℤ) + 2) (by omega)))
      atTop (𝓝 (x : EReal))
    simpa only [Function.comp_apply, MeasurableEquiv.apply_symm_apply] using hh
  · intro h μ hμ
    exact (step μ).2 (h _ ((isEnergyMeasure_iff hd hγ hc hν hP 0 μ).1 hμ))

theorem unique_transport {A B : ℝ → Prop} (h : ∀ x, A x ↔ B x) (hb : ∃! x, B x) :
    ∃! x, A x :=
  ⟨Classical.choose hb, (h _).2 (Classical.choose_spec hb).1,
    fun _ hy ↦ (Classical.choose_spec hb).2 _ ((h _).1 hy)⟩

theorem choose_transport {A B : ℝ → Prop} (h : ∀ x, A x ↔ B x)
    (ha : ∃! x, A x) (hb : ∃! x, B x) : Classical.choose ha = Classical.choose hb.exists :=
  hb.unique ((h _).1 (Classical.choose_spec ha).1) (Classical.choose_spec hb.exists)

theorem dissipationAvg_eq (μ : Env d → VectorMeasure (Vec d) (Mat d))
    (q : ℝ) (N : ℤ) (ξ : Vec d) (ω : Env d) :
    inviscidDissipationAvg μ q N ξ ω =
      AnomalousScaling.cellAvg (AnomalousScaling.cellIndex d (-N) (-2)) (fun y ↦
        let Q := AnomalousScaling.cube (AnomalousScaling.latticePt (-N) y) (-N)
        Homogenization.vecDot ξ (Homogenization.matVecMul ((volume Q).toReal⁻¹ • μ ω Q) ξ) ^ q) := by
  unfold inviscidDissipationAvg
  rw [avg_eq, cells_eq]
  simp only [cube_eq]
  rfl

theorem measure_event_eq (M : ABKModel d) (hM : M.P.toMeasure = P.map envEquiv)
    {A : Set (Env d)} {B : Set (ℤ → ShellField d)} (h : ∀ᵐ ω ∂P, (ω ∈ A ↔ envEquiv ω ∈ B)) :
    P A = M.P.toMeasure B := by
  rw [hM, MeasurableEquiv.map_apply]
  apply measure_congr
  filter_upwards [h] with ω hω
  exact propext hω

theorem event_pullback (M : ABKModel d) (hM : M.P.toMeasure = P.map envEquiv)
    {A : Set (Env d)} (hA : ∀ᵐ ω ∂P, ω ∈ A) (G : Set (ℤ → ShellField d)) :
    P ((envEquiv ⁻¹' G) ∩ A)ᶜ = M.P.toMeasure Gᶜ := by
  apply measure_event_eq M hM
  filter_upwards [hA] with ω hω
  simp [hω]

theorem shell_support_iff (μ : Measure (Shell d)) (x : Shell d) :
    shellEquiv x ∈ (μ.map shellEquiv).support ↔ x ∈ μ.support := by
  have he : Topology.IsInducing (shellEquiv : Shell d → ShellField d) := by
    constructor
    let proj : ShellField d → Algsuperdiff.Frozen.Assumptions.ShellAmbient d := fun j ↦ j.val
    have ht : Algsuperdiff.Frozen.Assumptions.shellFieldTopologicalSpace d =
        TopologicalSpace.induced proj inferInstance := rfl
    rw [ht]
    exact (show shellTopology d = TopologicalSpace.induced (proj ∘ shellEquiv) inferInstance from
      rfl).trans induced_compose.symm
  have hsymm : Continuous (shellEquiv.symm : ShellField d → Shell d) := by
    apply he.continuous_iff.mpr
    have heq : (shellEquiv : Shell d → ShellField d) ∘ shellEquiv.symm = id :=
      funext shellEquiv.apply_symm_apply
    rw [heq]
    exact continuous_id
  rw [Measure.mem_support_iff_forall, Measure.mem_support_iff_forall]
  constructor
  · intro h U hU
    have hpos := h (shellEquiv.symm ⁻¹' U) (hsymm.tendsto _ (by simpa using hU))
    rw [MeasurableEquiv.map_apply, Set.preimage_preimage] at hpos
    simpa only [MeasurableEquiv.symm_apply_apply, Set.preimage_id'] using hpos
  · intro h U hU
    rw [MeasurableEquiv.map_apply]
    exact h _ (he.continuous.tendsto _ hU)

theorem atomless_condDistrib_equiv {A B C : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] {μ : Measure A} [IsProbabilityMeasure μ]
    {F : A → B} (hF : Measurable F) {W : A → ℝ} (hW : Measurable W) (e : B ≃ᵐ C)
    (h : ∀ᵐ a ∂μ, NullSingletonClass (condDistrib W F μ (F a))) :
    ∀ᵐ a ∂μ, NullSingletonClass (condDistrib W (e ∘ F) μ ((e ∘ F) a)) := by
  let K := (condDistrib W F μ).comap e.symm e.symm.measurable
  have hEF := e.measurable.comp hF
  have hlaw : μ.map (fun x ↦ ((e ∘ F) x, W x)) = μ.map (e ∘ F) ⊗ₘ K := by
    ext S hS
    have heS : MeasurableSet ((Prod.map e id) ⁻¹' S) :=
      hS.preimage (e.measurable.prodMap measurable_id)
    calc
      _ = (μ.map (fun x ↦ (F x, W x))) ((Prod.map e id) ⁻¹' S) := by
        rw [Measure.map_apply (hEF.prod hW) hS, Measure.map_apply (hF.prod hW) heS]
        rfl
      _ = (μ.map F ⊗ₘ condDistrib W F μ) ((Prod.map e id) ⁻¹' S) := by
        rw [compProd_map_condDistrib hF.aemeasurable hW.aemeasurable]
      _ = (μ.map (e ∘ F) ⊗ₘ K) S := by
        rw [Measure.compProd_apply heS, Measure.compProd_apply hS,
          ← Measure.map_map e.measurable hF, lintegral_map_equiv]
        simp only [K, Kernel.comap_apply, MeasurableEquiv.symm_apply_apply]
        rfl
  have hK := ae_of_ae_map hEF.aemeasurable
    (condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hEF hW hlaw)
  filter_upwards [hK, h] with a ha ha'
  change condDistrib W (e ∘ F) μ ((e ∘ F) a) = K ((e ∘ F) a) at ha
  rw [ha]
  simpa only [K, Kernel.comap_apply, Function.comp_apply, MeasurableEquiv.symm_apply_apply] using ha'


theorem latticePt_eq (n : ℤ) (y : Fin d → ℤ) :
    latticePt n y = AnomalousScaling.latticePt n y := rfl

theorem quad_eq (A : Mat d) (ξ : Vec d) :
    ξ ⬝ᵥ (A *ᵥ ξ) = Homogenization.vecDot ξ (Homogenization.matVecMul A ξ) := rfl

theorem condIndep_transport {A I : Type} [m : MeasurableSpace A] [StandardBorelSpace A] (μ : Measure A)
    [IsFiniteMeasure μ] (W : I → A → ℝ) {m₁ m₂ : MeasurableSpace A} (h : m₁ = m₂)
    (h₁ : m₁ ≤ m) (h₂ : m₂ ≤ m) :
    iCondIndepFun m₁ h₁ W μ ↔ iCondIndepFun m₂ h₂ W μ := by
  subst m₂
  rfl


theorem vnorm_eq (ξ : Vec d) : vnorm ξ = Homogenization.Book.Ch02.vecNorm ξ := rfl
theorem matVec_eq (A : Mat d) (ξ : Vec d) : A *ᵥ ξ = Homogenization.matVecMul A ξ := rfl
/-- The compact pairing and the library pairing agree on one full-measure set for all tests. -/
theorem ninthPairing_ae [NeZero d] (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 4)
    (hc : 0 < cstar) (hP : IsShellModel P γ cstar) (ν : {v : ℝ // 0 < v}) :
    ∀ᵐ ω ∂P, ∀ Φ : NinthTest d,
      ninthPairing ν.1 ω Φ = QuenchedIntermittency.centralNinthPairing ν (envEquiv ω) Φ := by
  filter_upwards [ae_gradMatrix hd hγ hc ν.2 hP] with ω hω Φ
  have hmeas : MeasurableSet (cube (0 : Vec d) 0) := by
    rw [cube_eq]
    exact (AnomalousScaling.cube_isDomain (0 : Vec d) 0).1.measurableSet
  have hgrad := (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae
    ((ae_restrict_iff' hmeas).1 (hω 0))
  unfold ninthPairing QuenchedIntermittency.centralNinthPairing MatrixChaos.funPairing
    MatrixChaos.testMatrix MatrixChaos.frob
  rw [← cube_eq (0 : Vec d) (-2)]
  apply integral_congr_ae
  filter_upwards [hgrad] with x hx
  by_cases hm : WithLp.ofLp x ∈ cube (0 : Vec d) (-2)
  · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, hx (cube_subset_scale (by decide) hm)]
  · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm]

/-- Pull the simultaneous limit in the negative-Sobolev norms back to the compact shell space. -/
theorem ninthLimit_of_lib [NeZero d] (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 4)
    (hc : 0 < cstar) (hP : IsShellModel P γ cstar) {T}
    (hT : QuenchedIntermittency.IsCentralNinthLimit (toModel hd hγ hc one_pos hP) γ T) :
    IsNinthLimit P γ (T ∘ envEquiv) := by
  refine ⟨fun ω ↦ hT.1 _, fun s hs p hp ↦ ?_⟩
  obtain ⟨hmeas, hlim⟩ := hT.2 s hs p hp
  have heq (ν : {v : ℝ // 0 < v}) :
      (fun ω ↦ ninthSobolevNegNorm s (fun Φ ↦ ninthPairing ν.1 ω Φ - T (envEquiv ω) Φ)) =ᵐ[P]
      fun ω ↦ MatrixChaos.sobolevNegNorm s (fun Φ ↦
        QuenchedIntermittency.centralNinthPairing ν (envEquiv ω) Φ - T (envEquiv ω) Φ) := by
    filter_upwards [ninthPairing_ae hd hγ hc hP ν] with ω hω
    exact congrArg (MatrixChaos.sobolevNegNorm s) (funext fun Φ ↦ congrArg (· - T (envEquiv ω) Φ) (hω Φ))
  refine ⟨fun ν ↦ ((hmeas ν).comp_measurable envEquiv.measurable).congr (heq ν).symm, ?_⟩
  convert hlim using 1
  funext ν
  change _ = ∫⁻ ω, _ ∂(P.map envEquiv)
  rw [lintegral_map_equiv]
  exact lintegral_congr_ae ((heq ν).mono fun _ h ↦ congrArg (· ^ p) h)

theorem hasPropertyAN_of_gaussian (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 4)
    (P : Measure (Env d)) (hP : IsShellModel P γ cstar) (hrot : IsRotationInvariant P)
    (hG : IsCentredGaussian
      (fun (t : Vec d × Fin d × Fin d) (ω : Env d) ↦ (ω 0).1 t.1 t.2.1 t.2.2)
      P) :
    HasPropertyAN P := by
  let hν : (0 : ℝ) < 1 := zero_lt_one
  let M := toModel hd hγ hcstar.1 hν hP
  have hM := isShellModel_toModel hd hγ hcstar.1 hν hP
  have hMR := isRotationInvariant_toModel hd hγ hcstar.1 hν hP hrot
  let X (t : Vec d × Fin d × Fin d) (ω : ℤ → ShellField d) := (ω 0).val.1 t.1 t.2.1 t.2.2
  have hX (t : Vec d × Fin d × Fin d) : Measurable (X t) := by
    apply (measurable_pi_apply t.2.2).comp
    apply (measurable_pi_apply t.2.1).comp
    exact (ShellField.measurable_eval t.1).comp (measurable_pi_apply 0)
  have hG' : QuenchedIntermittency.IsCentredGaussianProcess X M.P.toMeasure := by
    change QuenchedIntermittency.IsCentredGaussianProcess X (P.map envEquiv)
    refine ⟨⟨fun I ↦ ?_⟩, fun t ↦ ?_⟩
    · have hI : Measurable (fun ω : ℤ → ShellField d ↦ I.restrict (X · ω)) :=
        Measurable.of_eval fun t ↦ hX t
      refine ⟨hI.aemeasurable, ?_⟩
      rw [Measure.map_map hI envEquiv.measurable]
      exact (hG.1.hasGaussianLaw I).isGaussian_map
    · rw [integral_map envEquiv.measurable.aemeasurable (hX t).aestronglyMeasurable]
      exact hG.2 t
  exact (hasPropertyAN_iff hd hγ hcstar.1 hν hP).2
    (QuenchedIntermittency.hasPropertyAN_of_gaussian d hd cstar hcstar γ hγ M hM hMR hG')

theorem hasPropertyAN_of_gaussian_add (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 4)
    (P : Measure (Env d)) (hP : IsShellModel P γ cstar) (hrot : IsRotationInvariant P)
    (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (j g r : Ω' → Shell d) (hj : Measurable j) (hg : Measurable g) (hr : Measurable r)
    (hlaw : P'.map j = P.map (fun ω ↦ ω 0))
    (hsum : ∀ ω' x, (j ω').1 x = (g ω').1 x + (r ω').1 x)
    (hindep : IndepFun g r P')
    (hG : IsCentredGaussian
      (fun (t : Vec d × Fin d × Fin d) (ω' : Ω') ↦ (g ω').1 t.1 t.2.1 t.2.2) P')
    (hsupp : (P'.map r).support ⊆ (P'.map g).support) :
    HasPropertyAN P := by
  let hν : (0 : ℝ) < 1 := zero_lt_one
  let M := toModel hd hγ hcstar.1 hν hP
  have hM := isShellModel_toModel hd hγ hcstar.1 hν hP
  have hMR := isRotationInvariant_toModel hd hγ hcstar.1 hν hP hrot
  apply (hasPropertyAN_iff hd hγ hcstar.1 hν hP).2
  refine QuenchedIntermittency.hasPropertyAN_of_gaussian_add d hd cstar hcstar γ hγ M hM hMR Ω' P'
    (shellEquiv ∘ j) (shellEquiv ∘ g) (shellEquiv ∘ r)
    (shellEquiv.measurable.comp hj) (shellEquiv.measurable.comp hg) (shellEquiv.measurable.comp hr)
    ?_ hsum (hindep.comp shellEquiv.measurable shellEquiv.measurable) hG ?_
  · rw [← Measure.map_map shellEquiv.measurable hj, hlaw,
      Measure.map_map shellEquiv.measurable (measurable_pi_apply (X := fun _ : ℤ ↦ Shell d) 0)]
    exact (toMeasure_shellMarginalLaw hP 0).symm
  · rw [← Measure.map_map shellEquiv.measurable hr, ← Measure.map_map shellEquiv.measurable hg]
    intro x hx
    obtain ⟨a, rfl⟩ := shellEquiv.surjective x
    exact (shell_support_iff _ _).2 (hsupp ((shell_support_iff _ _).1 hx))

theorem hasPropertyAN_of_atomless_weights (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 4)
    (P : Measure (Env d)) (hP : IsShellModel P γ cstar) (hrot : IsRotationInvariant P)
    (Ω' : Type) [MeasurableSpace Ω'] [StandardBorelSpace Ω'] (P' : Measure Ω')
    [IsProbabilityMeasure P'] (I : Type) [Countable I] (W : I → Ω' → ℝ)
    (F : I → Ω' → Shell d) (j : Ω' → Shell d) (hW : ∀ i, Measurable (W i))
    (hF : Measurable fun ω' i ↦ F i ω') (hj : Measurable j)
    (hlaw : P'.map j = P.map (fun ω ↦ ω 0))
    (hfin : ∀ᵐ ω' ∂P', ∀ R : ℝ, {i | ∃ x : Vec d, ‖x‖ ≤ R ∧ (F i ω').1 x ≠ 0}.Finite)
    (hsum : ∀ᵐ ω' ∂P', ∀ x : Vec d, (j ω').1 x = ∑' i, W i ω' • (F i ω').1 x)
    (hcond : iCondIndepFun (MeasurableSpace.comap (fun ω' i ↦ F i ω') inferInstance)
      hF.comap_le W P')
    (hatom : ∀ i, ∀ᵐ ω' ∂P', NullSingletonClass (condDistrib (W i) (fun ω' i ↦ F i ω') P' fun i ↦ F i ω')) :
    HasPropertyAN P := by
  let hν : (0 : ℝ) < 1 := zero_lt_one
  let M := toModel hd hγ hcstar.1 hν hP
  have hM := isShellModel_toModel hd hγ hcstar.1 hν hP
  have hMR := isRotationInvariant_toModel hd hγ hcstar.1 hν hP hrot
  let e : (I → Shell d) ≃ᵐ (I → ShellField d) := MeasurableEquiv.piCongrRight fun _ ↦ shellEquiv
  let Z : Ω' → I → Shell d := fun ω i ↦ F i ω
  have hZ : Measurable Z := hF
  have hLib : Measurable fun ω i ↦ shellEquiv (F i ω) := e.measurable.comp hZ
  apply (hasPropertyAN_iff hd hγ hcstar.1 hν hP).2
  refine QuenchedIntermittency.hasPropertyAN_of_atomless_weights d hd cstar hcstar γ hγ M hM hMR
    Ω' P' I W (fun i ↦ shellEquiv ∘ F i) (shellEquiv ∘ j) hW hLib (shellEquiv.measurable.comp hj)
    ?_ hfin hsum ?_ ?_
  · rw [← Measure.map_map shellEquiv.measurable hj, hlaw,
      Measure.map_map shellEquiv.measurable (measurable_pi_apply (X := fun _ : ℤ ↦ Shell d) 0)]
    exact (toMeasure_shellMarginalLaw hP 0).symm
  · have hm : (inferInstance : MeasurableSpace (I → ShellField d)).comap (e ∘ Z) =
        (inferInstance : MeasurableSpace (I → Shell d)).comap Z := by
      rw [← MeasurableSpace.comap_comp, e.measurableEmbedding.comap_eq]
    exact (condIndep_transport P' W hm hLib.comap_le hZ.comap_le).2 hcond
  · intro i
    exact atomless_condDistrib_equiv hZ (hW i) e (hatom i)

end
end IntermittencyChallenge.QI.Lemmas
end
