module

public import AnomalousScaling.LocalStability.Defs.Field
public import AnomalousScaling.LocalStability.Exact.Readout
public import AnomalousScaling.TwoLevel.Defs.ShellBand
public import AnomalousScaling.Frozen.Defs.IsWeakSolution
public import Homogenization.CoarseGraining.Definitions
import AnomalousScaling.Frozen.cube_isDomain
import AnomalousScaling.TwoLevel.Dipole.Representer
import Homogenization.Sobolev.W1p.ZeroExtensionGraph

/-!
# The adjoint solutions of the exact comparison

AZ Lemma `l.loc.exact`, `sections/12-local-stability.tex:227-257`. Here `W = z + □_L`,
`W' = z' + □_{L'}`, `ã_L` is `patchCoeff`, `ã_m` is `patchCoeffFine` and `f_ζ` is
`readoutDensity z' L' ζ`. The adjoint solutions `φ ∈ H¹₀(W)` and `φ⁺ ∈ H¹₀(□_m)` are any
functions with `-∇·ãᵗ∇φ = f_ζ`; `ψ = φ⁺ - φ`, so `∇ψ = ∇φ⁺ - ∇φ` on `W`.

* `readoutAdjoint_iff_isWeakSolution`: the equation of `φ` as `-∇·b∇φ = ∇·F_ζ`, which gives
  existence through `solutionZeroTrace`;
* `loc_exact_energy`: the energies of `φ`, `φ⁺` sum to at most `4 (σ̄_{L'} |W'|)⁻¹`;
* `loc_exact_psi`: `-∇·ã_Lᵗ∇ψ = -f_{m,L}·∇φ⁺` in `W`.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form DivergenceFormProcess.Decay
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.LocalStability.Whitney AnomalousScaling.TwoLevel

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

theorem isOpenBoundedConvexDomain_cube (x : Vec d) (l : ℤ) :
    IsOpenBoundedConvexDomain (cube x l) := by
  rw [show cube x l = Metric.ball x ((3 : ℝ) ^ l / 2) from azDipole_cube_eq_ball x l]
  exact isOpenBoundedConvexDomain_ball x (by positivity)

theorem isUniformlyElliptic_matTranspose {U : Set (Vec d)} {a : CoeffField d}
    (ha : IsUniformlyElliptic U a) : IsUniformlyElliptic U fun x ↦ matTranspose (a x) := by
  obtain ⟨h1, lam, hlam, h2⟩ := ha
  refine ⟨fun i j ↦ h1 j i, lam, hlam, ?_⟩
  filter_upwards [h2] with x hx ζ
  rw [vecDot_matVecMul_transpose, vecDot_comm]
  exact hx ζ

/-- `(a F)·G` is integrable for a bounded field `a` and `F, G ∈ L²`. -/
theorem integrable_vecDot_matVecMul {U : Set (Vec d)} {a : CoeffField d}
    (ha : ∀ i j, MemLp (fun x ↦ a x i j) ⊤ (volume.restrict U)) {F G : Vec d → Vec d}
    (hF : MemLp F 2 (volume.restrict U)) (hG : MemLp G 2 (volume.restrict U)) :
    Integrable (fun x ↦ vecDot (matVecMul (a x) (F x)) (G x)) (volume.restrict U) := by
  refine integrable_finsetSum _ fun i _ ↦ MemLp.integrable_mul (p := 2) (q := 2) ?_
    (memLp_pi_iff.1 hG i)
  exact memLp_finsetSum _ fun j _ ↦ (ha i j).fun_mul (r := 2) (memLp_pi_iff.1 hF j)

/-- `-∇·b∇φ = f_ζ` in `U ⊇ W'` is `-∇·b∇φ = ∇·F_ζ`. -/
theorem readoutAdjoint_iff_isWeakSolution [NeZero d] {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) {z' : Vec d} {L' : ℤ} (hsub : cube z' L' ⊆ U)
    (b : CoeffField d) (ζ : Vec d) (φ : ZeroTraceSobolev U) :
    (∀ t : ZeroTraceSobolev U,
        ∫ x in U, vecDot (matVecMul (b x)
            (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ) x))
          (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient t) x) =
          ∫ x in U, readoutDensity z' L' ζ x * ZeroTraceSobolev.toL2 t x) ↔
      IsWeakSolution U b 0 (((memLp_readoutFlux z' L' ζ).restrict U).toLp _) φ := by
  refine forall_congr' fun t ↦ ?_
  rw [integral_readoutDensity_mul_eq_neg_flux hU hsub]
  refine Eq.congr (integral_congr_ae (ae_of_all _ fun x ↦ by simp only [zero_add])) ?_
  refine congrArg _ (integral_congr_ae ?_)
  filter_upwards [((memLp_readoutFlux z' L' ζ).restrict U).coeFn_toLp] with x hx
  rw [hx]

/-- The energy of one adjoint solution whose field has symmetric part `σ I` on `W'`. -/
private theorem exact_energy [NeZero d] {U : Set (Vec d)} (hU : IsOpenBoundedConvexDomain U)
    {z' : Vec d} {L' : ℤ} (hsub : cube z' L' ⊆ U) {a : CoeffField d}
    (ha : IsUniformlyElliptic U a) {σ : ℝ} (hσ : 0 < σ)
    (hsym : ∀ x ∈ cube z' L', ∀ v : Vec d, vecDot v (matVecMul (a x) v) = σ * vecNormSq v)
    {ζ : Vec d} (hζ : vecNormSq ζ = 1) (φ : ZeroTraceSobolev U)
    (hφ : ∀ t : ZeroTraceSobolev U,
      ∫ x in U, vecDot (matVecMul (matTranspose (a x))
          (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ) x))
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient t) x) =
        ∫ x in U, readoutDensity z' L' ζ x * ZeroTraceSobolev.toL2 t x) :
    let Dφ : Vec d → Vec d := hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ)
    IntegrableOn (fun x ↦ vecDot (Dφ x) (matVecMul (a x) (Dφ x))) U ∧
      ∫ x in U, vecDot (Dφ x) (matVecMul (a x) (Dφ x)) ≤
        3 / 2 * (σ * (volume (cube z' L')).toReal)⁻¹ := by
  intro Dφ
  have hDφ : MemLp Dφ 2 (volume.restrict U) := Lp.memLp _
  have hI : IntegrableOn (fun x ↦ vecDot (Dφ x) (matVecMul (a x) (Dφ x))) U :=
    (integrable_vecDot_matVecMul ha.1 hDφ hDφ).congr (ae_of_all _ fun x ↦ vecDot_comm _ _)
  refine ⟨hI, ?_⟩
  set F := readoutFlux z' L' ζ with hF
  have hFL : MemLp F 2 (volume.restrict U) := (memLp_readoutFlux z' L' ζ).restrict U
  have hF0 : ∀ x ∉ cube z' L', F x = 0 := fun x hx ↦ Set.indicator_of_notMem hx _
  have hsq : Integrable (fun x ↦ vecNormSq (F x)) (volume.restrict U) := by
    unfold vecNormSq vecDot
    exact integrable_finsetSum _ fun k _ ↦
      (memLp_pi_iff.1 hFL k).integrable_mul (memLp_pi_iff.1 hFL k)
  have hFD : Integrable (fun x ↦ vecDot (F x) (Dφ x)) (volume.restrict U) :=
    integrable_finsetSum _ fun k _ ↦ (memLp_pi_iff.1 hFL k).integrable_mul (memLp_pi_iff.1 hDφ k)
  set E := ∫ x in U, vecDot (Dφ x) (matVecMul (a x) (Dφ x)) with hE
  have htest : E = -∫ x in U, vecDot (F x) (Dφ x) := by
    refine Eq.trans ?_ ((hφ φ).trans (integral_readoutDensity_mul_eq_neg_flux hU hsub ζ φ))
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only
    rw [vecDot_comm (matVecMul _ _), vecDot_matVecMul_transpose, vecDot_comm]
  have hint : Integrable (fun x ↦ (2 * σ)⁻¹ * vecNormSq (F x) +
      2⁻¹ * vecDot (Dφ x) (matVecMul (a x) (Dφ x))) (volume.restrict U) :=
    (hsq.const_mul _).add (hI.const_mul _)
  have hyoung : E ≤ (2 * σ)⁻¹ * (∫ x in U, vecNormSq (F x)) + 2⁻¹ * E := by
    conv_lhs => rw [htest, ← integral_neg]
    refine (integral_mono_ae hFD.neg hint ?_).trans_eq ?_
    swap
    · rw [integral_add (hsq.const_mul _) (hI.const_mul _), integral_const_mul,
        integral_const_mul]
    obtain ⟨lam, hlam, hell⟩ := ha.2
    filter_upwards [hell] with x hx
    simp only [Pi.neg_apply]
    by_cases hxW : x ∈ cube z' L'
    · rw [hsym x hxW]
      have h : -vecDot (F x) (Dφ x) = ∑ k, -(F x k * Dφ x k) := by
        simp only [vecDot, Finset.sum_neg_distrib]
      rw [h]
      simp only [vecNormSq, vecDot, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have h0 : 0 ≤ (2 * σ)⁻¹ * (F x k + σ * Dφ x k) ^ 2 := by positivity
      have e : (2 * σ)⁻¹ * (F x k + σ * Dφ x k) ^ 2 = (2 * σ)⁻¹ * (F x k * F x k) +
          2⁻¹ * (σ * (Dφ x k * Dφ x k)) + F x k * Dφ x k := by
        field_simp
        ring
      linarith only [h0, e]
    · rw [hF0 x hxW]
      have h0 : 0 ≤ vecDot (Dφ x) (matVecMul (a x) (Dφ x)) :=
        (mul_nonneg hlam.le (vecNormSq_nonneg _)).trans (hx _)
      simpa [vecDot, vecNormSq] using h0
  have hFint : ∫ x in U, vecNormSq (F x) ≤ 3 / 2 * (volume (cube z' L')).toReal⁻¹ := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.isOpen.measurableSet hsub
      fun x hx ↦ by rw [hF0 x hx.2]; simp [vecNormSq, vecDot]]
    exact integral_vecNormSq_readoutFlux_le hζ
  have h := mul_le_mul_of_nonneg_left hFint (inv_nonneg.2 hσ.le)
  rw [mul_inv] at hyoung
  rw [mul_inv]
  linarith only [hyoung, h]

/-- **The energies of the adjoint solutions** (AZ Lemma `l.loc.exact`, `12:244`):
`∫_W ∇φ·ã_L∇φ + ∫_{□_m} ∇φ⁺·ã_m∇φ⁺ ≤ 4 (σ̄_{L'} |W'|)⁻¹`, off the exceptional set. -/
theorem loc_exact_energy [NeZero d] {ν : ℝ} (hν : 0 < ν) {σbar : ℤ → ℝ} {z z' x₀ : Vec d}
    {L' L m : ℤ} (hlo : ∃ c > 0, ∀ l, c ≤ σbar l) (hhi : ∃ B, ∀ l ≤ L' + 1, σbar l ≤ B)
    (hL : L' ≤ L) (h₁ : cube z' L' ⊆ cube z L) (h₂ : cube z L ⊆ cube x₀ m)
    {ω : ℤ → ShellField d} (hω : Cutoff.LowerTailGood ω) {ζ : Vec d}
    (hζ : Book.Ch02.vecNorm ζ = 1) (φ : ZeroTraceSobolev (cube z L))
    (φp : ZeroTraceSobolev (cube x₀ m))
    (hφ : ∀ t : ZeroTraceSobolev (cube z L),
      ∫ x in cube z L, vecDot (matVecMul
          (matTranspose (patchCoeff ν σbar (cube z' L') L' L ω x))
          (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ) x))
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient t) x) =
        ∫ x in cube z L, readoutDensity z' L' ζ x * ZeroTraceSobolev.toL2 t x)
    (hφp : ∀ t : ZeroTraceSobolev (cube x₀ m),
      ∫ x in cube x₀ m, vecDot (matVecMul
          (matTranspose (patchCoeffFine ν σbar (cube z' L') L' L m ω x))
          (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φp) x))
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient t) x) =
        ∫ x in cube x₀ m, readoutDensity z' L' ζ x * ZeroTraceSobolev.toL2 t x) :
    let Dφ : Vec d → Vec d := hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ)
    let Dφp : Vec d → Vec d := hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φp)
    let aL := patchCoeff ν σbar (cube z' L') L' L ω
    let am := patchCoeffFine ν σbar (cube z' L') L' L m ω
    IntegrableOn (fun x ↦ vecDot (Dφ x) (matVecMul (aL x) (Dφ x))) (cube z L) ∧
      IntegrableOn (fun x ↦ vecDot (Dφp x) (matVecMul (am x) (Dφp x))) (cube x₀ m) ∧
      (∫ x in cube z L, vecDot (Dφ x) (matVecMul (aL x) (Dφ x))) +
          (∫ x in cube x₀ m, vecDot (Dφp x) (matVecMul (am x) (Dφp x))) ≤
        4 * (σbar L' * (volume (cube z' L')).toReal)⁻¹ := by
  intro Dφ Dφp aL am
  have hσ : 0 < σbar L' := by
    obtain ⟨c, hc, h⟩ := hlo
    exact hc.trans_le (h L')
  have hζ' : vecNormSq ζ = 1 := by rw [← Book.Ch02.vecNorm_sq_eq_vecNormSq, hζ, one_pow]
  have hsym : ∀ x ∈ cube z' L', ∀ v : Vec d,
      vecDot v (matVecMul (aL x) v) = σbar L' * vecNormSq v := by
    intro x hx v
    have hN : WithLp.toLp 2 x ∈ nearNeighbourhood (cube z' L') L' := by
      have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
      exact Metric.self_subset_thickening
        (mul_pos (mul_pos two_pos (Real.sqrt_pos.2 hd)) (zpow_pos three_pos _)) _ ⟨x, hx, rfl⟩
    have hskew : vecDot v (matVecMul (shellBand ω L' L x) v) = 0 := by
      have h := vecDot_matVecMul_transpose v v (shellBand ω L' L x)
      rw [matTranspose_shellBand, vecDot_comm (matVecMul _ v)] at h
      have hneg : matVecMul (-shellBand ω L' L x) v = -matVecMul (shellBand ω L' L x) v :=
        Matrix.neg_mulVec _ _
      have hdot : vecDot v (-matVecMul (shellBand ω L' L x) v) =
          -vecDot v (matVecMul (shellBand ω L' L x) v) := by
        simp only [vecDot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
      rw [hneg, hdot] at h
      linarith only [h]
    have ha : aL x = σbar L' • (1 : Mat d) + shellBand ω L' L x := by
      refine (patchCoeff_of_mem_nearNeighbourhood hω hL hN).trans (congrArg _ ?_)
      rw [coeffField_eq_add_shellBand ν ω L' L x, add_sub_cancel_left]
    have hmul : matVecMul (aL x) v = σbar L' • v + matVecMul (shellBand ω L' L x) v := by
      rw [ha]
      change (σbar L' • (1 : Mat d) + shellBand ω L' L x).mulVec v = _
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      rfl
    rw [hmul]
    change dotProduct v (_ + _) = _
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    change σbar L' * vecNormSq v + vecDot v (matVecMul (shellBand ω L' L x) v) = _
    rw [hskew, add_zero]
  have h1 := exact_energy (isOpenBoundedConvexDomain_cube z L) h₁
    (isUniformlyElliptic_patchCoeff hν hlo hhi (cube_isDomain z L).2.1) hσ hsym hζ' φ hφ
  have h2 := exact_energy (isOpenBoundedConvexDomain_cube x₀ m) (h₁.trans h₂)
    (isUniformlyElliptic_patchCoeffFine hν hlo hhi (cube_isDomain x₀ m).2.1) hσ
    (fun x hx v ↦ (vecDot_patchCoeffFine v).trans (hsym x hx v)) hζ' φp hφp
  refine ⟨h1.1, h2.1, (add_le_add h1.2 h2.2).trans ?_⟩
  have h0 : 0 ≤ (σbar L' * (volume (cube z' L')).toReal)⁻¹ :=
    inv_nonneg.2 (mul_nonneg hσ.le ENNReal.toReal_nonneg)
  linarith only [h0]

/-- **The equation of `ψ`** (AZ Lemma `l.loc.exact`, `12:244`):
`-∇·ã_Lᵗ∇ψ = -f_{m,L}·∇φ⁺` in `W`, with `ψ = φ⁺ - φ`. -/
theorem loc_exact_psi [NeZero d] {ν : ℝ} (hν : 0 < ν) {σbar : ℤ → ℝ} {z z' x₀ : Vec d}
    {L' L m : ℤ} (hlo : ∃ c > 0, ∀ l, c ≤ σbar l) (hhi : ∃ B, ∀ l ≤ L' + 1, σbar l ≤ B)
    (h₂ : cube z L ⊆ cube x₀ m) (ω : ℤ → ShellField d) (ζ : Vec d)
    (φ : ZeroTraceSobolev (cube z L)) (φp : ZeroTraceSobolev (cube x₀ m))
    (hφ : ∀ t : ZeroTraceSobolev (cube z L),
      ∫ x in cube z L, vecDot (matVecMul
          (matTranspose (patchCoeff ν σbar (cube z' L') L' L ω x))
          (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ) x))
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient t) x) =
        ∫ x in cube z L, readoutDensity z' L' ζ x * ZeroTraceSobolev.toL2 t x)
    (hφp : ∀ t : ZeroTraceSobolev (cube x₀ m),
      ∫ x in cube x₀ m, vecDot (matVecMul
          (matTranspose (patchCoeffFine ν σbar (cube z' L') L' L m ω x))
          (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φp) x))
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient t) x) =
        ∫ x in cube x₀ m, readoutDensity z' L' ζ x * ZeroTraceSobolev.toL2 t x)
    (t : ZeroTraceSobolev (cube z L)) :
    let Dφ : Vec d → Vec d := hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ)
    let Dφp : Vec d → Vec d := hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φp)
    ∫ x in cube z L, vecDot (matVecMul
          (matTranspose (patchCoeff ν σbar (cube z' L') L' L ω x)) (Dφp x - Dφ x))
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient t) x) =
      ∫ x in cube z L, -vecDot (bandForcing ω m L x) (Dφp x) * ZeroTraceSobolev.toL2 t x := by
  intro Dφ Dφp
  have hWc : IsOpenBoundedConvexDomain (cube z L) := isOpenBoundedConvexDomain_cube z L
  have hUc : IsOpenBoundedConvexDomain (cube x₀ m) := isOpenBoundedConvexDomain_cube x₀ m
  have hWm : MeasurableSet (cube z L) := hWc.isOpen.measurableSet
  have hUm : MeasurableSet (cube x₀ m) := hUc.isOpen.measurableSet
  -- representatives, and the extension of the test function by zero
  obtain ⟨τ, hτ1, hτ2⟩ := ZeroTraceSobolev.exists_h10Function hWc t
  obtain ⟨Φ, -, hΦ2⟩ := ZeroTraceSobolev.exists_h10Function hUc φp
  set τ' : H10Function (cube x₀ m) := τ.extendByZeroToOpenSuperset hWm hUc.isOpen h₂ with hτ'
  set T : ZeroTraceSobolev (cube x₀ m) := ZeroTraceSobolev.ofH10Function τ' with hT
  set Dt : Vec d → Vec d := ⇑(hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient t)) with hDt
  have hτgrad : τ.toH1Function.grad =ᵐ[volume.restrict (cube z L)] Dt := by
    filter_upwards [τ.toH1Function.coeFn_gradToHilbertVectorL2,
      coeFn_hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient t)] with x h1 h2
    rw [hDt, h2, ← hτ2, h1]
    rfl
  have hτval : (τ.toH1Function.toFun : Vec d → ℝ) =ᵐ[volume.restrict (cube z L)]
      ZeroTraceSobolev.toL2 t := hτ1 ▸ τ.toH1Function.coeFn_toScalarL2.symm
  have hTgrad : (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient T) : Vec d → Vec d)
      =ᵐ[volume.restrict (cube x₀ m)] τ'.toH1Function.grad := by
    filter_upwards [τ'.toH1Function.coeFn_gradToHilbertVectorL2,
      coeFn_hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient T)] with x h1 h2
    rw [h2, hT, ZeroTraceSobolev.gradient_ofH10Function, h1]
    rfl
  have hTval : (ZeroTraceSobolev.toL2 T : Vec d → ℝ) =ᵐ[volume.restrict (cube x₀ m)]
      τ'.toH1Function.toFun := by
    rw [hT, ZeroTraceSobolev.toL2_ofH10Function]
    exact τ'.toH1Function.coeFn_toScalarL2
  have hΦgrad : Φ.toH1Function.grad =ᵐ[volume.restrict (cube x₀ m)] Dφp := by
    filter_upwards [Φ.toH1Function.coeFn_gradToHilbertVectorL2,
      coeFn_hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φp)] with x h1 h2
    simp only [Dφp]
    rw [h2, ← hΦ2, h1]
    rfl
  have h0g : ∀ x ∉ cube z L, τ'.toH1Function.grad x = 0 := fun x hx ↦
    Set.indicator_of_notMem hx _
  have h0v : ∀ x ∉ cube z L, τ'.toH1Function.toFun x = 0 := fun x hx ↦
    Set.indicator_of_notMem hx _
  have h1g : ∀ x ∈ cube z L, τ'.toH1Function.grad x = τ.toH1Function.grad x := fun x hx ↦
    Set.indicator_of_mem hx _
  have h1v : ∀ x ∈ cube z L, τ'.toH1Function.toFun x = τ.toH1Function.toFun x := fun x hx ↦
    Set.indicator_of_mem hx _
  have hres (f : Vec d → ℝ) (hf : ∀ x ∉ cube z L, f x = 0) :
      ∫ x in cube x₀ m, f x = ∫ x in cube z L, f x :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hUm h₂ fun x hx ↦ hf x hx.2
  have hgradW : ∀ᵐ x ∂volume.restrict (cube z L), τ'.toH1Function.grad x = Dt x := by
    filter_upwards [hτgrad, ae_restrict_mem hWm] with x hx hxW
    rw [h1g x hxW, hx]
  have hvalW : ∀ᵐ x ∂volume.restrict (cube z L),
      τ'.toH1Function.toFun x = ZeroTraceSobolev.toL2 t x := by
    filter_upwards [hτval, ae_restrict_mem hWm] with x hx hxW
    rw [h1v x hxW, hx]
  -- the equation of `φ⁺`, restricted to `W`
  set aL := patchCoeff ν σbar (cube z' L') L' L ω with haLdef
  set am := patchCoeffFine ν σbar (cube z' L') L' L m ω with hamdef
  have hp : ∫ x in cube z L, vecDot (matVecMul (matTranspose (am x)) (Dφp x)) (Dt x) =
      ∫ x in cube z L, readoutDensity z' L' ζ x * ZeroTraceSobolev.toL2 t x := by
    have hl : ∫ x in cube x₀ m, vecDot (matVecMul (matTranspose (am x)) (Dφp x))
          (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient T) x) =
        ∫ x in cube z L, vecDot (matVecMul (matTranspose (am x)) (Dφp x)) (Dt x) := by
      rw [integral_congr_ae (g := fun x ↦ vecDot (matVecMul (matTranspose (am x)) (Dφp x))
        (τ'.toH1Function.grad x)) (by filter_upwards [hTgrad] with x hx; rw [hx]),
        hres _ fun x hx ↦ by simp [h0g x hx, vecDot]]
      refine integral_congr_ae ?_
      filter_upwards [hgradW] with x hx
      rw [hx]
    have hr : ∫ x in cube x₀ m, readoutDensity z' L' ζ x * ZeroTraceSobolev.toL2 T x =
        ∫ x in cube z L, readoutDensity z' L' ζ x * ZeroTraceSobolev.toL2 t x := by
      rw [integral_congr_ae (g := fun x ↦ readoutDensity z' L' ζ x * τ'.toH1Function.toFun x)
        (by filter_upwards [hTval] with x hx; rw [hx]),
        hres _ fun x hx ↦ by rw [h0v x hx, mul_zero]]
      refine integral_congr_ae ?_
      filter_upwards [hvalW] with x hx
      rw [hx]
    rw [← hl, ← hr]
    exact hφp T
  -- the fresh shells as a drift
  set K : Vec d → Mat d := shellBand ω L m with hK
  have hK1 : ∀ i j, ContDiff ℝ 1 fun x ↦ K x i j := fun i j ↦
    (contDiff_shellBand ω L m i j).of_le one_le_two
  have hdrift : ∫ x in cube z L, vecDot (matVecMul (K x) (Dφp x)) (Dt x) =
      -∫ x in cube z L, ZeroTraceSobolev.toL2 t x * vecDot (bandForcing ω m L x) (Dφp x) := by
    have h := integral_vecDot_matVecMul_grad_eq_neg hUm hUc.isBoundedDomain hK1
      (matTranspose_shellBand ω L m) Φ τ'
    have hl : ∫ x in cube x₀ m, vecDot (matVecMul (K x) (Φ.toH1Function.grad x))
          (τ'.toH1Function.grad x) =
        ∫ x in cube z L, vecDot (matVecMul (K x) (Dφp x)) (Dt x) := by
      rw [hres _ fun x hx ↦ by simp [h0g x hx, vecDot]]
      refine integral_congr_ae ?_
      filter_upwards [hgradW, ae_restrict_of_ae_restrict_of_subset h₂ hΦgrad] with x hx hx'
      rw [hx, hx']
    have hr : ∫ x in cube x₀ m, τ'.toH1Function.toFun x *
          vecDot (skewFieldDiv K x) (Φ.toH1Function.grad x) =
        ∫ x in cube z L, ZeroTraceSobolev.toL2 t x * vecDot (bandForcing ω m L x) (Dφp x) := by
      rw [hres _ fun x hx ↦ by rw [h0v x hx, zero_mul]]
      refine integral_congr_ae ?_
      filter_upwards [hvalW, ae_restrict_of_ae_restrict_of_subset h₂ hΦgrad] with x hx hx'
      rw [hx, hx']
      rfl
    rw [← hl, ← hr]
    exact h
  -- subtract
  have haL : IsUniformlyElliptic (cube z L) aL :=
    isUniformlyElliptic_patchCoeff hν hlo hhi (cube_isDomain z L).2.1
  have haLt := isUniformlyElliptic_matTranspose haL
  have hDφ : MemLp Dφ 2 (volume.restrict (cube z L)) := Lp.memLp _
  have hDφp : MemLp Dφp 2 (volume.restrict (cube z L)) :=
    (show MemLp Dφp 2 (volume.restrict (cube x₀ m)) from Lp.memLp _).mono_measure
      (Measure.restrict_mono h₂ le_rfl)
  have hDtL : MemLp Dt 2 (volume.restrict (cube z L)) := Lp.memLp _
  have hKt (i j : Fin d) : MemLp (fun x ↦ K x i j) ⊤ (volume.restrict (cube z L)) := by
    have : IsFiniteMeasure (volume.restrict (cube z L)) :=
      isFiniteMeasure_restrict.2 (cube_isDomain z L).2.1.measure_lt_top.ne
    obtain ⟨C, hC⟩ := (cube_isDomain z L).2.1.isCompact_closure.exists_bound_of_continuousOn
      (hK1 i j).continuous.continuousOn
    exact MemLp.of_bound (hK1 i j).continuous.aestronglyMeasurable C
      (ae_restrict_of_forall_mem hWm fun x hx ↦ hC x (subset_closure hx))
  have hI1 := integrable_vecDot_matVecMul haLt.1 hDφp hDtL
  have hI2 := integrable_vecDot_matVecMul haLt.1 hDφ hDtL
  have hI3 := integrable_vecDot_matVecMul hKt hDφp hDtL
  have hsplit : ∫ x in cube z L, vecDot (matVecMul (matTranspose (am x)) (Dφp x)) (Dt x) =
      (∫ x in cube z L, vecDot (matVecMul (matTranspose (aL x)) (Dφp x)) (Dt x)) -
        ∫ x in cube z L, vecDot (matVecMul (K x) (Dφp x)) (Dt x) := by
    rw [← integral_sub hI1 hI3]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have ham : am x = aL x + K x := by
      simp only [hamdef, patchCoeffFine, hK]
      rw [coeffField_eq_add_shellBand ν ω L m x, add_sub_cancel_left]
    have hKx : matTranspose (K x) = -K x := matTranspose_shellBand ω L m x
    have hT' : matTranspose (am x) = matTranspose (aL x) - K x := by
      rw [ham, show matTranspose (aL x + K x) = matTranspose (aL x) + matTranspose (K x) from
        Matrix.transpose_add _ _, hKx, sub_eq_add_neg]
    simp only [hT']
    simp only [vecDot, matVecMul, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
  have hdiff : ∫ x in cube z L, vecDot (matVecMul (matTranspose (aL x)) (Dφp x - Dφ x)) (Dt x) =
      (∫ x in cube z L, vecDot (matVecMul (matTranspose (aL x)) (Dφp x)) (Dt x)) -
        ∫ x in cube z L, vecDot (matVecMul (matTranspose (aL x)) (Dφ x)) (Dt x) := by
    rw [← integral_sub hI1 hI2]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [vecDot, matVecMul, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, sub_mul]
  have hrhs : ∫ x in cube z L, -vecDot (bandForcing ω m L x) (Dφp x) * ZeroTraceSobolev.toL2 t x =
      -∫ x in cube z L, ZeroTraceSobolev.toL2 t x * vecDot (bandForcing ω m L x) (Dφp x) := by
    rw [← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  rw [hdiff, hrhs, ← hdrift, hφ t, ← hp, hsplit]
  ring

end AnomalousScaling.LocalStability
