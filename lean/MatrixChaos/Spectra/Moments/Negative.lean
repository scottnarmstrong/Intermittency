module

public import MatrixChaos.Spectra.Defs
public import MatrixChaos.Spectra.Moments.Restart
import MatrixChaos.Common.Direction.EnergyDir
import MatrixChaos.Kernel.K2
import MatrixChaos.Spectra.Brownian.Pathwise
import MatrixChaos.Spectra.FlowSpace
import MatrixChaos.Spectra.Moments.ArgmaxLimit
import MatrixChaos.Spectra.Moments.Limit
import MatrixChaos.Spectra.Moments.Pressure
import MatrixChaos.Spectra.Moments.Select
import MatrixChaos.Spectra.QR.Algebra
import MatrixChaos.Spectra.Tilt.Directional
import MatrixChaos.Separable.Restart.Chaos
import Mathlib.MeasureTheory.Function.SimpleFuncDense

/-! Inverse moments of the directional and the trace masses at a fixed scale (`12-spectra.tex:109`). -/

public section

open MeasureTheory ProbabilityTheory Matrix Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal

namespace MatrixChaos.Spectra

variable {d : ℕ} [NeZero d] {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 β : ℝ}
  {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- `e^{-Bn} |Γ_n e_m|²`. -/
private noncomputable def columnDensity (σS2 σΩ2 β : ℝ)
    (E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (n : ℕ) (m : Fin d)
    (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-(spectraB d (energyExponent d σS2 β) * (n : ℝ≥0))) *
    ‖WithLp.toLp 2 (detOneFlow σS2 σΩ2 β E' n ω x *ᵥ Pi.single m 1)‖ ^ 2

omit [NeZero d] in
private theorem continuous_columnDensity (hE' : IsSmoothContVersion hX β E') (n : ℕ) (m : Fin d)
    (ω : Ω) : Continuous (columnDensity σS2 σΩ2 β E' n m ω) := by
  exact continuous_const.mul (((PiLp.continuous_toLp 2 _).comp
    ((continuous_detOneFlow hE' n ω).matrix_mulVec continuous_const)).norm.pow 2)

omit [NeZero d] in
private theorem measurable_columnDensity_past (hk0 : k₀ 0 = 1) (hE' : IsSmoothContVersion hX β E')
    (n : ℕ) (m : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable[augmentedFiltration P X (fun u => measurable_pi_iff.2 (hX.measurable u)) n]
      fun ω => columnDensity σS2 σΩ2 β E' n m ω x := by
  have : PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hm := (Separable.stronglyMeasurable_sepChaos_filtration hX hk0 β hE'.1.2.2 n x).measurable
  have hc : Continuous fun A : Matrix (Fin d) (Fin d) ℝ =>
      Real.exp (-(spectraB d (energyExponent d σS2 β) * (n : ℝ≥0))) *
        ‖WithLp.toLp 2 ((Real.exp (β ^ 2 * tensorH σS2 σΩ2 * (n : ℝ≥0) / 2) • A) *ᵥ
          Pi.single m 1)‖ ^ 2 :=
    continuous_const.mul (((PiLp.continuous_toLp 2 _).comp
      ((continuous_const_smul _).matrix_mulVec continuous_const)).norm.pow 2)
  exact hc.measurable.comp hm

/-- The inverse moments of the largest column density have rate at most `K_tr`. -/
private theorem lintegral_iSup_columnDensity_rpow_le (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hk : SatisfiesK2 k₀ 1 φ) (hv0 : 0 < energyExponent d σS2 β)
    (hE' : IsSmoothContVersion hX β E') (n : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (hL : IsDriftedBrownian (fun t ω => qrLog (detOneFlow σS2 σΩ2 β E' t ω x * 1)
      (detOneFlow_mul_frame_det_ne_zero hE' (Ξ := fun _ => 1) (fun _ => one_mem _) t ω x))
      (qrDrift d hd (energyExponent d σS2 β))
      (Matrix.of fun i j => spectraK d hd (energyExponent d σS2 β) *
        projSumZero d (Pi.single j 1) i) P) {r : ℝ} (hr : 0 < r) :
    ∫⁻ ω, ENNReal.ofReal (⨆ m, columnDensity σS2 σΩ2 β E' n m ω x) ^ (-r) ∂P ≤
      ENNReal.ofReal (((d : ℝ) ^ 2) ^ r *
        Real.exp (traceK d hd (energyExponent d σS2 β) hv0 (-r) * n)) := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  let Γ (ω : Ω) := detOneFlow σS2 σΩ2 β E' n ω x
  let b := spectraB d (energyExponent d σS2 β)
  let M (ω : Ω) := Real.log (matrixOpNorm (Γ ω))
  have hexp (ω : Ω) (i : Fin d) := (qrLog_exp_bounds (Γ ω) 1 (one_mem _)
    (detOneFlow_mul_frame_det_ne_zero hE' (Ξ := fun _ => 1) (fun _ => one_mem _) n ω x) i).2
  have hΓ (ω : Ω) : 0 < matrixOpNorm (Γ ω) := (Real.exp_pos _).trans_le (hexp ω 0)
  have key := lintegral_exp_max_le_traceK hd hv0 hL (ae_qrLog_detOneFlow_mem_sumZero hd hS hΩ
    (hk.satisfiesK1 hd) (Kernel.k2_apply_zero hk) hE' x (one_mem _)) hr n (M := M)
    fun ω i => (Real.le_log_iff_exp_le (hΓ ω)).2 (hexp ω i)
  have hle (ω : Ω) : ((d : ℝ) ^ 2)⁻¹ * Real.exp (-(b * (n : ℝ≥0)) + 2 * M ω) ≤
      ⨆ m, columnDensity σS2 σΩ2 β E' n m ω x := by
    obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ
      (fun m => ‖WithLp.toLp 2 ((Γ ω).col m)‖) ⟨(0 : Fin d), Finset.mem_univ 0⟩
    have h1 := matrixOpNorm_le_columns (Γ ω) (fun k => hm k (Finset.mem_univ k)) (norm_nonneg _)
    refine le_trans ?_ (le_ciSup (f := fun m => columnDensity σS2 σΩ2 β E' n m ω x)
      (Set.finite_range _).bddAbove m)
    have h2 := pow_le_pow_left₀ (hΓ ω).le h1 2
    rw [Real.exp_add, show Real.exp (2 * M ω) = matrixOpNorm (Γ ω) ^ 2 by
      rw [show 2 * M ω = ((2 : ℕ) : ℝ) * M ω by norm_num, Real.exp_nat_mul, Real.exp_log (hΓ ω)],
      columnDensity, mulVec_single_one, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    rw [inv_mul_le_iff₀ (by positivity), ← mul_pow]
    exact h2
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (((d : ℝ) ^ 2) ^ r) *
        ENNReal.ofReal (Real.exp (-(b * (n : ℝ≥0)) + 2 * M ω) ^ (-r)) ∂P := by
      refine lintegral_mono fun ω => ?_
      refine (ennreal_rpow_neg_le_rpow_neg (ENNReal.ofReal_le_ofReal (hle ω)) hr.le).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
        Real.mul_rpow (by positivity) (Real.exp_nonneg _), Real.inv_rpow (by positivity),
        Real.rpow_neg (by positivity), inv_inv]
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (by positivity)]
      gcongr
      exact key

/-- In a frame with first column `e_m` the tilt at `θ_e` is the column density. -/
private theorem ae_tiltWeight_eq_columnDensity (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hk : SatisfiesK2 k₀ 1 φ) (hv0 : 0 < energyExponent d σS2 β)
    (hE' : IsSmoothContVersion hX β E') (n : ℕ) {F : Fin d → Matrix (Fin d) (Fin d) ℝ}
    (hF : ∀ m, F m ∈ orthogonalGroup (Fin d) ℝ) (hFc : ∀ m, (fun i => F m i 0) = Pi.single m 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂P, ∀ m, ∀ (Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (hΞm : Measurable Ξ)
      (hΞ : ∀ x, Ξ x ∈ orthogonalGroup (Fin d) ℝ), Ξ x = F m →
        tiltWeight σS2 σΩ2 β E' hd hv0 (thetaE d) thetaE_mem_sumZero Ξ hΞm hΞ n ω x
          (detOneFlow_mul_frame_det_ne_zero hE' hΞ n ω x) =
            columnDensity σS2 σΩ2 β E' n m ω x := by
  filter_upwards [ae_all_iff.2 fun m => ae_qrLog_detOneFlow_mem_sumZero hd hS hΩ
    (hk.satisfiesK1 hd) (Kernel.k2_apply_zero hk) hE' x (hF m)] with ω hω m Ξ hΞm hΞ he
  have hL (A : Matrix (Fin d) (Fin d) ℝ) (hA : A = F m)
      (hdet : (detOneFlow σS2 σΩ2 β E' n ω x * A).det ≠ 0) :
      qrLog (detOneFlow σS2 σΩ2 β E' n ω x * A) hdet ∈ sumZero d := by
    subst hA
    exact hω m n
  rw [tiltWeight_thetaE_eq hd hv0 hΞm hΞ n ω x _ (hL _ he _), he, hFc, columnDensity]

omit [NeZero d] in
private theorem measurable_columnDensity (hk0 : k₀ 0 = 1) (hE' : IsSmoothContVersion hX β E')
    (n : ℕ) (m : Fin d) : Measurable fun z : EuclideanSpace ℝ (Fin d) × Ω =>
      columnDensity σS2 σΩ2 β E' n m z.2 z.1 :=
  (measurable_uncurry_of_continuous_of_measurable
    (u := fun x ω => columnDensity σS2 σΩ2 β E' n m ω x)
    (fun ω => continuous_columnDensity hE' n m ω) fun x =>
      (measurable_columnDensity_past hk0 hE' n m x).mono
        ((augmentedFiltration P X _).le n) le_rfl)

variable {hd : 2 ≤ d} {hv0 : 0 < energyExponent d σS2 β}
  {hE' : IsSmoothContVersion hX β E'} {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))} {p r : ℝ}
  {C : ℝ≥0∞}
  (hR : ∀ (Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (hΞm : Measurable Ξ)
    (hΞ : ∀ x, Ξ x ∈ orthogonalGroup (Fin d) ℝ),
    ∃ σ σn : Ω → Measure (EuclideanSpace ℝ (Fin d)), IsTiltLimit hX β hd hv0 (thetaE d) Ξ σ ∧
      AEMeasurable σn P ∧
      (∀ᵐ ω ∂P, σ ω = (σn ω).withDensity fun x => ENNReal.ofReal
        (tiltWeight σS2 σΩ2 β E' hd hv0 (thetaE d) thetaE_mem_sumZero Ξ hΞm hΞ n ω x
          (detOneFlow_mul_frame_det_ne_zero hE' hΞ n ω x))) ∧
      ∀ A, MeasurableSet[augmentedFiltration P X
          (fun u => measurable_pi_iff.2 (hX.measurable u)) n] A →
        (∀ B, MeasurableSet B → ∫⁻ ω in A, σn ω B ∂P = P A * volume B) ∧
        ∫⁻ ω in A, (σn ω Q / volume Q) ^ (-(p * (1 + r) / (r - p))) ∂P ≤ C * P A)
  (hL : ∀ (x : EuclideanSpace ℝ (Fin d)) (Ξ : Matrix (Fin d) (Fin d) ℝ)
    (hΞ : Ξ ∈ orthogonalGroup (Fin d) ℝ),
    IsDriftedBrownian (fun t ω => qrLog (detOneFlow σS2 σΩ2 β E' t ω x * Ξ)
      (detOneFlow_mul_frame_det_ne_zero hE' (Ξ := fun _ => Ξ) (fun _ => hΞ) t ω x))
      (qrDrift d hd (energyExponent d σS2 β))
      (Matrix.of fun i j => spectraK d hd (energyExponent d σS2 β) *
        projSumZero d (Pi.single j 1) i) P)
  (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2) (hk : SatisfiesK2 k₀ 1 φ)
  {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
  {dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hν : IsEnergyLimit hX β ν dens)
  (hQ : MeasurableSet Q) (hQ0 : volume Q ≠ 0) (hQt : volume Q ≠ ⊤) (hp : 0 < p) (hpr : p < r)
  (hC : C ≠ ⊤)

include hR hL hS hΩ hk hQ hQ0 hQt hp hpr hC

/-- Inverse moments of a directional mass at a fixed scale. -/
theorem lintegral_energyDir_rpow_neg_le {ξ : Fin d → ℝ} (hξ : ξ ⬝ᵥ ξ = 1) :
    ∫⁻ ω, (energyDir (ν ω) (dens ω) (hν.1 ω) ξ hξ Q / volume Q) ^ (-p) ∂P ≤ C ^ ((r - p) / r) *
      ENNReal.ofReal (Real.exp (energyK (energyExponent d σS2 β) (-r) * n)) ^ (p / r) := by
  obtain ⟨Ξ₀, hΞ₀, rfl⟩ := exists_orthogonal_first_column hξ
  refine (lintegral_mass_rpow_neg_le (Kernel.k2_apply_zero hk) hd hv0 hE' n hQ hQ0 hQt hp hpr hC hR
    (T := Unit) (Ξ := fun _ _ => Ξ₀) (S := fun _ => ()) (fun _ => measurable_const)
    (fun _ _ => hΞ₀) measurable_const fun _ σ hσ => ?_).trans_eq ?_
  · filter_upwards [tilt_measures_directional_energy hd hS hΩ hk hv0 hσ Ξ₀ hΞ₀ (fun _ => rfl) rfl
      ν dens hν] with ω hω
    rw [hω]
  · congr 2
    have h (x) := lintegral_tiltWeight_rpow_neg hd hv0 hE' (Ξ := fun _ => Ξ₀) measurable_const
      (fun _ => hΞ₀) x (hL x Ξ₀ hΞ₀) n r
    simp only [h, NNReal.coe_natCast]
    rw [setLIntegral_const, mul_left_comm, ENNReal.inv_mul_cancel hQ0 hQt, mul_one]

omit hL in
include hν in
/-- The bound for the trace mass with a direction selected by the past in the cells of a finite
measurable partition. -/
private theorem lintegral_trace_rpow_neg_le_selected
    (hloc : ∀ Ξ Ξ' σ σ', IsTiltLimit hX β hd hv0 (thetaE d) Ξ σ →
      IsTiltLimit hX β hd hv0 (thetaE d) Ξ' σ' → ∀ A, MeasurableSet A → (∀ x ∈ A, Ξ' x = Ξ x) →
        ∀ᵐ ω ∂P, (σ ω).restrict A = (σ' ω).restrict A)
    {F : Fin d → Matrix (Fin d) (Fin d) ℝ} (hF : ∀ m, F m ∈ orthogonalGroup (Fin d) ℝ)
    (hFc : ∀ m, (fun i => F m i 0) = Pi.single m 1) {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {c : EuclideanSpace ℝ (Fin d) → ι} (hc : Measurable c)
    {S : Ω → ι → Fin d} (hSm : Measurable[augmentedFiltration P X
      (fun u => measurable_pi_iff.2 (hX.measurable u)) n] S) :
    ∫⁻ ω, (ν ω Q / volume Q) ^ (-p) ∂P ≤ C ^ ((r - p) / r) * ((volume Q)⁻¹ *
      ∫⁻ x in Q, ∫⁻ ω, ENNReal.ofReal (columnDensity σS2 σΩ2 β E' n (S ω (c x)) ω x) ^ (-r) ∂P) ^
        (p / r) := by
  classical
  have hFc1 (m : Fin d) : (fun k => F m k 0) ⬝ᵥ (fun k => F m k 0) = 1 := by rw [hFc]; simp
  refine (lintegral_mass_rpow_neg_le (Kernel.k2_apply_zero hk) hd hv0 hE' n hQ hQ0 hQt hp hpr hC hR
    (T := ι → Fin d) (Ξ := fun s x => F (s (c x))) (S := S)
    (fun s => (Measurable.of_discrete (f := fun i => F (s i))).comp hc)
    (fun s x => hF _) hSm fun s σ hσ => ?_).trans_eq ?_
  · have hsum := tilt_apply_eq_sum_energyDir hd hS hΩ hk hv0
      (fun Ξ h1 h2 => (hR Ξ h1 h2).imp fun σ h => h.choose_spec.1) hloc hν hc
      (Ξ₀ := fun i => F (s i)) (fun i => hF _) (fun i => hFc1 _) hσ hQ
    filter_upwards [hsum] with ω hω
    rw [hω]
    refine (Finset.sum_le_sum fun i _ => energyDir_le_trace (hν.1 ω) (hFc1 _) _).trans_eq ?_
    have hU : Q = ⋃ i, Q ∩ c ⁻¹' {i} := by
      ext x
      simp
    conv_rhs => rw [hU]
    rw [measure_iUnion (fun i j hij => Set.disjoint_left.2 fun x hx hy =>
      hij (hx.2.symm.trans hy.2)) fun i => hQ.inter (hc (measurableSet_singleton i)),
      tsum_fintype]
  · congr 3
    refine lintegral_congr fun x => lintegral_congr_ae ?_
    filter_upwards [ae_tiltWeight_eq_columnDensity hd hS hΩ hk hv0 hE' n hF hFc x] with ω hω
    exact congrArg (fun y => ENNReal.ofReal y ^ (-r)) (hω (S ω (c x)) _ _ _ rfl)

include hν in
/-- Inverse moments of the trace mass at a fixed scale. -/
theorem lintegral_trace_rpow_neg_le
    (hloc : ∀ Ξ Ξ' σ σ', IsTiltLimit hX β hd hv0 (thetaE d) Ξ σ →
      IsTiltLimit hX β hd hv0 (thetaE d) Ξ' σ' → ∀ A, MeasurableSet A → (∀ x ∈ A, Ξ' x = Ξ x) →
        ∀ᵐ ω ∂P, (σ ω).restrict A = (σ' ω).restrict A) :
    ∫⁻ ω, (ν ω Q / volume Q) ^ (-p) ∂P ≤ C ^ ((r - p) / r) *
      ENNReal.ofReal (((d : ℝ) ^ 2) ^ r *
        Real.exp (traceK d hd (energyExponent d σS2 β) hv0 (-r) * n)) ^ (p / r) := by
  have hr : 0 < r := hp.trans hpr
  have hk0 := Kernel.k2_apply_zero hk
  choose F hF hFc using fun m : Fin d => exists_orthogonal_first_column
    (by simp : (Pi.single m 1 : Fin d → ℝ) ⬝ᵥ Pi.single m 1 = 1)
  let g (N : ℕ) := SimpleFunc.approxOn (id : EuclideanSpace ℝ (Fin d) → _) measurable_id univ 0
    (mem_univ _) N
  have hg (x) : Tendsto (fun N => g N x) atTop (𝓝 x) :=
    SimpleFunc.tendsto_approxOn measurable_id (mem_univ _) (by simp)
  choose A hA hAmax using fun x => @exists_measurable_argmax d _ Ω (augmentedFiltration P X
    (fun u => measurable_pi_iff.2 (hX.measurable u)) n)
      (fun m ω => columnDensity σS2 σΩ2 β E' n m ω x)
      fun m => measurable_columnDensity_past hk0 hE' n m x
  have hstep (N : ℕ) := lintegral_trace_rpow_neg_le_selected (hE' := hE') hR hS hΩ hk hν hQ hQ0 hQt hp
    hpr hC hloc hF hFc (c := fun x => (⟨g N x, SimpleFunc.mem_range_self _ x⟩ : (g N).range))
    (g N).measurable.subtype_mk (S := fun ω i => A i.1 ω)
    (@Measurable.of_eval _ _ _ (_) _ _ fun i => hA i.1)
  have : IsFiniteMeasure (volume.restrict Q) := ⟨by simpa using hQt.lt_top⟩
  have hlim := tendsto_lintegral_argmax_rpow_neg (μ := volume.restrict Q) (r := r)
    (measurable_columnDensity hk0 hE' n) (continuous_columnDensity hE' n)
    (K := ENNReal.ofReal (Real.exp (energyK (energyExponent d σS2 β) (-r) * (n : ℝ≥0))))
    ENNReal.ofReal_ne_top (fun m x => by
      rw [← lintegral_tiltWeight_rpow_neg hd hv0 hE' (Ξ := fun _ => F m) measurable_const
        (fun _ => hF m) x (hL x _ (hF m)) n r]
      refine le_of_eq (lintegral_congr_ae ?_)
      filter_upwards [ae_tiltWeight_eq_columnDensity hd hS hΩ hk hv0 hE' n hF hFc x] with ω hω
      rw [hω m (fun _ => F m) _ _ rfl]) hg
    (fun x => (hA x).mono ((augmentedFiltration P X _).le n) le_rfl) hAmax
  have hCf : C ^ ((r - p) / r) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (div_nonneg (sub_nonneg.2 hpr.le) hr.le) hC
  refine (ge_of_tendsto' (ENNReal.Tendsto.const_mul ((ENNReal.continuous_rpow_const.tendsto _).comp
    (ENNReal.Tendsto.const_mul hlim (.inr (ENNReal.inv_ne_top.2 hQ0)))) (.inr hCf)) hstep).trans ?_
  gcongr
  refine (mul_le_mul_right (lintegral_mono fun x => lintegral_iSup_columnDensity_rpow_le hd hS hΩ hk
    hv0 hE' n x (hL x 1 (one_mem _)) hr) _).trans_eq ?_
  rw [setLIntegral_const, mul_left_comm, ENNReal.inv_mul_cancel hQ0 hQt, mul_one]

end MatrixChaos.Spectra
