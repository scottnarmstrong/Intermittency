module

public import IntermittentField.Exponents.Second.Pass2.Cell
public import IntermittentField.Exponents.Second.Pass2.Sphere
public import IntermittentField.Frozen.Defs.dissipationMoment
import IntermittentField.Exponents.Conventions.Frob.Zero
import IntermittentField.Exponents.Dimension.Sphere
import IntermittentField.Frozen.isEnergyMeasure_properties
import IntermittentField.Genealogy.Descent.Average
import AnomalousScaling.TwoLevel.Window.Objects
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.Paths

/-!
# Second order, Pass 2: integration over the sphere (08:260-262)

The bounds of `extwo_avg_B` and `extwo_avg_Y` hold for every unit vector `ξ`. Integrating over
`σ` (Tonelli) turns `𝔼 ⨍_Q ξ·𝕐_Q ξ` into `𝒟_q(N)` (`extwo_integ_Y`), and, with
`d^{-p/2}|B|_F^p ≤ ∫|Bξ|^p dσ` and `𝒮⁰_p ≤ 𝔼⨍|𝔹_Q|_F^p`, a bound for `𝒮⁰_p` (`extwo_integ_B`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
  IntermittentField.Dimension
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} [NeZero d]

theorem extwo_avg_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Set (Fin d → ℤ)) (hS : S.Finite)
    (F : (Fin d → ℤ) → Ω → ℝ) (hF : ∀ y ∈ S, AEMeasurable (F y) P) (hn : ∀ y ω, 0 ≤ F y ω) :
    (Nat.card S : ℝ≥0∞)⁻¹ * ∑ᶠ y : S, ∫⁻ ω, ENNReal.ofReal (F y ω) ∂P =
      ∫⁻ ω, ENNReal.ofReal (∑ m ∈ hS.toFinset, (Nat.card S : ℝ)⁻¹ * F m ω) ∂P := by
  rw [← gndesc_lintegral_cellAvg hS (fun (y : S) ω ↦ F y ω) (fun y ↦ hF y y.2) (fun y ω ↦ hn _ _)]
  exact lintegral_congr fun ω ↦ by rw [extwo_cellAvg_eq S hS (fun y ↦ F y ω)]

omit [NeZero d] in
/-- Tonelli over the sphere. -/
theorem extwo_swap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] [IsProbabilityMeasure (sphereProb d)] (G : Ω → USphere d → ℝ)
    (hG : AEMeasurable (Function.uncurry G) (P.prod (sphereProb d))) (hn : ∀ ω ζ, 0 ≤ G ω ζ)
    (hc : ∀ ω, Continuous (G ω)) :
    ∫⁻ ζ, ∫⁻ ω, ENNReal.ofReal (G ω ζ) ∂P ∂sphereProb d = ∫⁻ ω, ENNReal.ofReal (∫ ζ, G ω ζ ∂sphereProb d) ∂P := by
  rw [← lintegral_lintegral_swap (by exact hG.ennreal_ofReal)]
  refine lintegral_congr fun ω ↦ ?_
  rw [ofReal_integral_eq_lintegral_ofReal ((hc ω).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (Eventually.of_forall (hn ω))]

omit [NeZero d] in
theorem extwo_vecNorm_sphere (ζ : USphere d) : vecNorm (WithLp.ofLp ζ.1) = 1 := by
  simp [vecNorm]

omit [NeZero d] in
theorem extwo_quad_nonneg {A : Mat d} (hA : A.PosSemidef) (x : Vec d) : 0 ≤ vecDot x (matVecMul A x) := by
  have := hA.dotProduct_mulVec_nonneg x
  simpa [vecDot, matVecMul, dotProduct, Matrix.mulVec] using this

omit [NeZero d] in
/-- Joint measurability of `(ω, ζ) ↦ f (A ω) (ζ)` for a continuous `f`. -/
theorem extwo_joint_aemeasurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure (sphereProb d)] {A : Ω → Mat d}
    (hA : AEMeasurable A P) {f : Mat d → Vec d → ℝ} (hf : Continuous (Function.uncurry f)) :
    AEMeasurable (fun z : Ω × USphere d ↦ f (A z.1) (WithLp.ofLp z.2.1)) (P.prod (sphereProb d)) := by
  have h1 : AEMeasurable (fun z : Ω × USphere d ↦ A z.1) (P.prod (sphereProb d)) := hA.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have h2 : Measurable fun z : Ω × USphere d ↦ WithLp.ofLp z.2.1 :=
    (PiLp.continuous_ofLp 2 _).measurable.comp (measurable_subtype_coe.comp measurable_snd)
  exact hf.measurable.comp_aemeasurable (h1.prodMk h2.aemeasurable)

/-- `⨍_Q 𝔼 (ξ·|Q|⁻¹𝓜(Q) ξ)^q`, over the cells `Q ∈ 𝒞_{-N}(A_*)`. -/
@[expose] noncomputable def extwoAvgY (M : ABKModel d) (μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d))
    (N : ℤ) (q : ℝ) (ξ : Vec d) : ℝ≥0∞ :=
  (Nat.card (cellIndex d (-N) (0 - 2)) : ℝ≥0∞)⁻¹ * ∑ᶠ y : cellIndex d (-N) (0 - 2),
    ∫⁻ ω, ENNReal.ofReal (max (vecDot ξ (matVecMul ((volume (cube (latticePt (-N) (y : Fin d → ℤ)) (-N))).toReal⁻¹ •
      μ ω (cube (latticePt (-N) (y : Fin d → ℤ)) (-N))) ξ)) 0 ^ q) ∂M.P.toMeasure

/-- `⨍_Q 𝔼 |𝔹_Q ξ|^{2q}` at `ν = 0`. -/
@[expose] noncomputable def extwoAvgB (M : ABKModel d) (N : ℤ) (q : ℝ) (ξ : Vec d) : ℝ≥0∞ :=
  (Nat.card (cellIndex d (-N) (0 - 2)) : ℝ≥0∞)⁻¹ * ∑ᶠ y : cellIndex d (-N) (0 - 2),
    ∫⁻ ω, ENNReal.ofReal (vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-N) (y : Fin d → ℤ)) (-N) ω) ξ) ^
      (2 * q)) ∂M.P.toMeasure

/-- `𝒟_q(N) = ∫ (⨍_Q 𝔼 (ξ·𝕐_Q ξ)^q) dσ(ξ)`. -/
theorem extwo_integ_Y (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ (N : ℤ) (hN : 2 ≤ N) (q : ℝ), 1 ≤ q →
      dissipationMoment M μ q N hN = ∫⁻ ζ, extwoAvgY M μ N q (WithLp.ofLp ζ.1) ∂sphereProb d := by
  obtain ⟨C, γA, -, hγA, H2⟩ := isEnergyMeasure_properties d hd cstar hc
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot μ hμ N hN q hq ↦ ?_⟩
  have hσ := isProbabilityMeasure_sphereProb (d := d) (by omega)
  have hSf : (cellIndex d (-N) (0 - 2)).Finite := finite_cellIndex d _ _
  set Z := hSf.toFinset with hZ
  set w : ℝ := (Nat.card (cellIndex d (-N) (0 - 2)) : ℝ)⁻¹ with hw
  have hY : ∀ m : Fin d → ℤ, Measurable fun ω ↦ (volume (cube (latticePt (-N) m) (-N))).toReal⁻¹ •
      μ ω (cube (latticePt (-N) m) (-N)) := fun m ↦ extwo_energyMeasure_meas hμ.2.1 _ (measurableSet_cube _ _)
  have hf : Continuous (Function.uncurry fun (A : Mat d) (v : Vec d) ↦ max (vecDot v (matVecMul A v)) 0 ^ q) := by
    refine Continuous.rpow_const ?_ fun _ ↦ Or.inr (by linarith)
    unfold vecDot matVecMul; fun_prop
  set G : (ℤ → ShellField d) → USphere d → ℝ := fun ω ζ ↦ ∑ m ∈ Z, w * (max (vecDot (WithLp.ofLp ζ.1)
    (matVecMul ((volume (cube (latticePt (-N) m) (-N))).toReal⁻¹ • μ ω (cube (latticePt (-N) m) (-N)))
      (WithLp.ofLp ζ.1))) 0 ^ q) with hG
  have hGn : ∀ ω ζ, 0 ≤ G ω ζ := fun ω ζ ↦ Finset.sum_nonneg fun m _ ↦
    mul_nonneg (by positivity) (Real.rpow_nonneg (le_max_right _ _) _)
  have hGc : ∀ ω, Continuous (G ω) := fun ω ↦ by
    refine continuous_finsetSum _ fun m _ ↦ continuous_const.mul (Continuous.rpow_const ?_ fun _ ↦ Or.inr (by linarith))
    have : Continuous fun ζ : USphere d ↦ WithLp.ofLp ζ.1 :=
      (PiLp.continuous_ofLp 2 _).comp continuous_subtype_val
    unfold vecDot matVecMul; fun_prop
  have hGm : AEMeasurable (Function.uncurry G) (M.P.toMeasure.prod (sphereProb d)) :=
    Finset.aemeasurable_fun_sum Z fun m _ ↦ (extwo_joint_aemeasurable (hY m).aemeasurable hf).const_mul w
  have hA : ∀ ζ : USphere d, extwoAvgY M μ N q (WithLp.ofLp ζ.1) = ∫⁻ ω, ENNReal.ofReal (G ω ζ) ∂M.P.toMeasure := fun ζ ↦
    extwo_avg_eq (cellIndex d (-N) (0 - 2)) hSf (fun m ω ↦ max (vecDot (WithLp.ofLp ζ.1)
      (matVecMul ((volume (cube (latticePt (-N) m) (-N))).toReal⁻¹ • μ ω (cube (latticePt (-N) m) (-N)))
        (WithLp.ofLp ζ.1))) 0 ^ q) (fun m _ ↦ (hf.measurable.comp ((hY m).prodMk measurable_const)).aemeasurable)
      (fun m ω ↦ Real.rpow_nonneg (le_max_right _ _) _)
  simp_rw [hA]
  rw [extwo_swap G hGm hGn hGc]
  refine lintegral_congr_ae ?_
  filter_upwards [(H2 γ hγ hle M hM hrot μ hμ).1] with ω hω
  refine congrArg ENNReal.ofReal ((extwo_cellAvg_eq (cellIndex d (-N) (0 - 2)) hSf (fun y ↦
    ∫ ζ : USphere d, vecDot (WithLp.ofLp ζ.1) (matVecMul (((volume (cube (latticePt (-N) y) (-N))).toReal)⁻¹ •
      μ ω (cube (latticePt (-N) y) (-N))) (WithLp.ofLp ζ.1)) ^ q ∂sphereProb d)).trans ?_)
  have hcm : ∀ m : Fin d → ℤ, Continuous fun ζ : USphere d ↦ max (vecDot (WithLp.ofLp ζ.1)
      (matVecMul ((volume (cube (latticePt (-N) m) (-N))).toReal⁻¹ • μ ω (cube (latticePt (-N) m) (-N)))
        (WithLp.ofLp ζ.1))) 0 ^ q := fun m ↦ by
    refine Continuous.rpow_const ?_ fun _ ↦ Or.inr (by linarith)
    have : Continuous fun ζ : USphere d ↦ WithLp.ofLp ζ.1 :=
      (PiLp.continuous_ofLp 2 _).comp continuous_subtype_val
    unfold vecDot matVecMul; fun_prop
  show _ = ∫ ζ, ∑ m ∈ Z, w * (max (vecDot (WithLp.ofLp ζ.1) (matVecMul ((volume (cube (latticePt (-N) m) (-N))).toReal⁻¹ •
    μ ω (cube (latticePt (-N) m) (-N))) (WithLp.ofLp ζ.1))) 0 ^ q) ∂sphereProb d
  rw [integral_finsetSum _ fun m _ ↦ ((hcm m).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).const_mul w]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
  simp only
  rw [max_eq_left (extwo_quad_nonneg ((hω _ (measurableSet_cube _ _)).smul (by positivity)) _)]

/-- `𝒮⁰_{2q}(N)` is controlled by the sphere average of `|𝔹_Q ξ|^{2q}`. -/
theorem extwo_integ_B (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ e' : Vec d, vecNorm e' = 1 →
      ∀ (N : ℤ) (hN : 2 ≤ N) (q : ℝ), 1 ≤ q →
      ENNReal.ofReal ((d : ℝ) ^ (-q)) * inviscidStructureFn M e' (2 * q) N hN ≤
        ∫⁻ ζ, extwoAvgB M N q (WithLp.ofLp ζ.1) ∂sphereProb d := by
  obtain ⟨γF, hγF, HF⟩ := exconv_frob_zero d hd cstar hc
  obtain ⟨γm, hm, HM⟩ := extwo_inviscid_aemeasurable d hd cstar hc
  refine ⟨min γF γm, lt_min hγF hm, fun γ hγ hle M hM hrot e' he N hN q hq ↦ ?_⟩
  have hσ := isProbabilityMeasure_sphereProb (d := d) (by omega)
  have hSf : (cellIndex d (-N) (0 - 2)).Finite := finite_cellIndex d _ _
  set Z := hSf.toFinset with hZ
  set w : ℝ := (Nat.card (cellIndex d (-N) (0 - 2)) : ℝ)⁻¹ with hw
  have hmS : ∀ m ∈ Z, m - 0 ∈ cellIndex d (-N) (0 - 2) := fun m hm' ↦ by
    rw [sub_zero]; exact (Set.Finite.mem_toFinset hSf).1 hm'
  have hB : ∀ m ∈ Z, AEMeasurable (fun ω ↦ inviscidCellMatrix 0 (latticePt (-N) m) (-N) ω) M.P.toMeasure :=
    fun m hm' ↦ HM γ hγ (hle.trans (min_le_right _ _)) M hM hrot N hN m (hmS m hm')
  have hf : Continuous (Function.uncurry fun (A : Mat d) (v : Vec d) ↦ vecNorm (matVecMul A v) ^ (2 * q)) := by
    refine Continuous.rpow_const ?_ fun _ ↦ Or.inr (by linarith)
    unfold vecNorm matVecMul; fun_prop
  have hfv : ∀ v : Vec d, Continuous fun A : Mat d ↦ vecNorm (matVecMul A v) ^ (2 * q) := fun v ↦ by
    refine Continuous.rpow_const ?_ fun _ ↦ Or.inr (by linarith)
    unfold vecNorm matVecMul; fun_prop
  have hfv' : ∀ (ω : ℤ → ShellField d) (m : Fin d → ℤ), Continuous fun ζ : USphere d ↦
      vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-N) m) (-N) ω) (WithLp.ofLp ζ.1)) ^ (2 * q) :=
    fun ω m ↦ (extwo_sphere_cont _).rpow_const fun _ ↦ Or.inr (by linarith)
  set G : (ℤ → ShellField d) → USphere d → ℝ := fun ω ζ ↦ ∑ m ∈ Z, w *
    (vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-N) m) (-N) ω) (WithLp.ofLp ζ.1)) ^ (2 * q)) with hG
  have hGn : ∀ ω ζ, 0 ≤ G ω ζ := fun ω ζ ↦ Finset.sum_nonneg fun m _ ↦
    mul_nonneg (by positivity) (Real.rpow_nonneg (vecNorm_nonneg _) _)
  have hGc : ∀ ω, Continuous (G ω) := fun ω ↦ by
    refine continuous_finsetSum _ fun m _ ↦ continuous_const.mul (Continuous.rpow_const ?_ fun _ ↦ Or.inr (by linarith))
    exact (extwo_sphere_cont _)
  have hGm : AEMeasurable (Function.uncurry G) (M.P.toMeasure.prod (sphereProb d)) :=
    Finset.aemeasurable_fun_sum Z fun m _ ↦ (extwo_joint_aemeasurable (hB m ‹_›) hf).const_mul w
  have hA : ∀ ζ : USphere d, extwoAvgB M N q (WithLp.ofLp ζ.1) = ∫⁻ ω, ENNReal.ofReal (G ω ζ) ∂M.P.toMeasure :=
    fun ζ ↦ extwo_avg_eq (cellIndex d (-N) (0 - 2)) hSf (fun m ω ↦
      vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-N) m) (-N) ω) (WithLp.ofLp ζ.1)) ^ (2 * q))
      (fun m hm' ↦ (hfv (WithLp.ofLp ζ.1)).measurable.comp_aemeasurable (hB m ((Set.Finite.mem_toFinset hSf).2 hm')))
      (fun m ω ↦ Real.rpow_nonneg (vecNorm_nonneg _) _)
  simp_rw [hA]
  rw [extwo_swap G hGm hGn hGc]
  have hS := (HF γ hγ (hle.trans (min_le_left _ _)) M hM hrot e' e' he he (2 * q) (by linarith) 0 (-N)
    (by omega)).1
  simp only [sub_neg_eq_add, zero_add] at hS
  have hdq : (d : ℝ) ^ (-q) = (d : ℝ) ^ (-(2 * q / 2)) := by congr 1; ring
  calc ENNReal.ofReal ((d : ℝ) ^ (-q)) * inviscidStructureFn M e' (2 * q) N hN
      ≤ ENNReal.ofReal ((d : ℝ) ^ (-q)) * ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (-N) (0 - 2)) fun y ↦
          MatrixChaos.frobNorm (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω) ^ (2 * q)) ∂M.P.toMeasure := by
        gcongr
    _ = ∫⁻ ω, ENNReal.ofReal ((d : ℝ) ^ (-q) * cellAvg (cellIndex d (-N) (0 - 2)) fun y ↦
          MatrixChaos.frobNorm (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω) ^ (2 * q)) ∂M.P.toMeasure := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun ω ↦ ?_
        rw [ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := by
        refine lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_
        rw [extwo_cellAvg_eq (cellIndex d (-N) (0 - 2)) hSf (fun m ↦
          MatrixChaos.frobNorm (inviscidCellMatrix 0 (latticePt (-N) m) (-N) ω) ^ (2 * q))]
        show _ ≤ ∫ ζ, ∑ m ∈ Z, w * (vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-N) m) (-N) ω)
          (WithLp.ofLp ζ.1)) ^ (2 * q)) ∂sphereProb d
        rw [integral_finsetSum _ fun m _ ↦ ((hfv' ω m).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).const_mul w, Finset.mul_sum]
        refine Finset.sum_le_sum fun m _ ↦ ?_
        rw [integral_const_mul, ← mul_assoc, mul_comm ((d : ℝ) ^ (-q)) w, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [hdq]
        exact extwo_frob_le_sphere (by omega) _ (by linarith)

end IntermittentField
