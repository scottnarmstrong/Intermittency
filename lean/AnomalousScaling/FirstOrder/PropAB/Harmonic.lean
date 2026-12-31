module

public import AnomalousScaling.FirstOrder.Defs.Quantities
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import Algsuperdiff.Section4.Support.Dirichlet
import AnomalousScaling.FirstOrder.Defs.Displays
import AnomalousScaling.FirstOrder.PropAB.Cells
import AnomalousScaling.Frozen.const_isUniformlyElliptic
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Compare.Pairing
import AnomalousScaling.Prelim.HomogDet.Identities
import AnomalousScaling.Prelim.HomogJ.Poisson
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import AnomalousScaling.TwoLevel.ChainC.HarmonicSplit

/-!
# Forced problems of one shell: one cube of the sharp chain

AZ `(e.fo.constant)` (`sections/13-first-order.tex:137-142`) and the step of the proof of
`l.fo.propagation`(a) on one cube (`13:144-150`): a forced solution `v`, minus the solution `ψ`
of a constant-coefficient problem, is close to a harmonic function.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support
open Homogenization.Book.Ch02 (vecNorm vecNorm_sq_eq_vecNormSq)
open scoped ENNReal Topology

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

/-- **`(e.fo.constant)`** (`13:137-142`): if `Z ∈ H¹₀(U)` solves `-σΔZ = ∇·b` in
`U = x + □_t`, then `3^{-t} ‖Z‖_{L̲²(U)} ≤ C 𝗊(U;b)`. -/
theorem fo_constant (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (t : ℤ) (σ : ℝ), 0 < σ → ∀ b : Vec d → Vec d,
      MemVectorL2 (cube x t) b → ∀ Z : H10Function (cube x t),
        IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (cube x t) Z.toH1Function b →
        (3 : ℝ) ^ (-t) * normalizedL2On (cube x t) Z.toH1Function.toFun ≤
          C * foNegForcing σ x t b := by
  obtain ⟨C, hC, H⟩ := exists_l2_le_besovNegSeminorm_forcing d
  refine ⟨C, hC, fun x t σ hσ b hb Z hZ ↦ ?_⟩
  have key : ∀ U : Set (Vec d), U = rotCube 1 x t → MemVectorL2 U b → ∀ W : H10Function U,
      IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) U W.toH1Function b →
      ENNReal.ofReal ((3 : ℝ) ^ (-t) * normalizedL2On U W.toH1Function.toFun) ≤
        ENNReal.ofReal (C * σ⁻¹ * (3 : ℝ) ^ (-((1 / 4 : ℝ) * t))) *
          besovNegSeminorm (1 / 4) 1 x t (fun y ↦ b y - volumeAverageVec U b) := by
    rintro U rfl hbU W hW
    exact H 1 (one_mem _) x t (1 / 4) (by norm_num) (by norm_num) σ hσ b hbU W hW
  have h := key (cube x t) (compare_rotCube_one x t).symm hb Z hZ
  have : IsFiniteMeasure (volume.restrict (cube x t)) :=
    isFiniteMeasure_restrict.2 (compare_cube_domain x t).2.2.1
  have hfin : besovNegSeminorm (1 / 4) 1 x t
      (fun y ↦ b y - volumeAverageVec (cube x t) b) ≠ ∞ :=
    foProp_besovNegSeminorm_ne_top (by norm_num) (MemLp.sub hb (memLp_const _))
  have h0 : 0 ≤ C * σ⁻¹ * (3 : ℝ) ^ (-((1 / 4 : ℝ) * t)) :=
    mul_nonneg (mul_nonneg hC.le (inv_nonneg.2 hσ.le)) (Real.rpow_nonneg zero_le_three _)
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul h0,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg h0 ENNReal.toReal_nonneg)] at h
  refine h.trans_eq ?_
  rw [foNegForcing, show -((1 / 4 : ℝ) * t) = -(t : ℝ) / 4 by ring]
  ring

/-- The sum of the solutions of two constant-coefficient problems. -/
private theorem foProp_laplacian_add {U : Set (Vec d)} {σ : ℝ} {u w : H1Function U}
    {f g h : Vec d → Vec d} (hf : MemVectorL2 U f) (hg : MemVectorL2 U g)
    (hu : IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) U u f)
    (hw : IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) U w g) (hfg : ∀ y, f y + g y = h y) :
    IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) U (u + w) h := by
  intro φ
  have hmat : ∀ (z : H1Function U) (y : Vec d),
      vecDot (matVecMul (σ • (1 : Mat d)) (z.grad y)) (φ.toH1Function.grad y) =
        σ * vecDot (z.grad y) (φ.toH1Function.grad y) := fun z y ↦ by
    rw [matVecMul_scalarMatrix σ (z.grad y), vecDot_smul_left]
  have hint : ∀ F : Vec d → Vec d, MemVectorL2 U F →
      IntegrableOn (fun y ↦ vecDot (F y) (φ.toH1Function.grad y)) U := fun F hF ↦
    integrableOn_vecDot_of_memVectorL2 hF φ.toH1Function.grad_memVectorL2
  have h1 := hu φ
  have h2 := hw φ
  simp only [hmat, integral_const_mul] at h1 h2 ⊢
  have hadd : ∀ F G H : Vec d → Vec d, MemVectorL2 U F → MemVectorL2 U G →
      (∀ y, F y + G y = H y) → (∫ y in U, vecDot (H y) (φ.toH1Function.grad y)) =
        (∫ y in U, vecDot (F y) (φ.toH1Function.grad y)) +
          ∫ y in U, vecDot (G y) (φ.toH1Function.grad y) := fun F G H hF hG he ↦ by
    rw [← integral_add (hint F hF) (hint G hG)]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    change vecDot (H y) _ = _
    rw [← he y]
    exact add_dotProduct _ _ _
  rw [hadd _ _ (u + w).grad u.grad_memVectorL2 w.grad_memVectorL2
      (fun y ↦ by rw [H1Function.add_grad]), mul_add, h1, h2, hadd f g h hf hg hfg, neg_add]

/-- The distance to a harmonic function on one cube (`13:144-150`). -/
theorem foProp_harmonic_approx (d : ℕ) [NeZero d] (hd : 2 ≤ d) {s : ℝ}
    (hs : 0 < s) (hs8 : s ≤ 1 / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (t : ℤ) (η : CoeffField d),
      IsUniformlyElliptic (cube x t) η →
      ∀ ν : ℝ, 0 < ν → (∀ᵐ y ∂volume.restrict (cube x t), symmPart (η y) = ν • (1 : Mat d)) →
      ∀ σ : ℝ, 0 < σ → ∀ g b : Vec d → Vec d, MemVectorL2 (cube x t) g →
        fracSeminorm s (cube x t) g ≠ ∞ → MemVectorL2 (cube x t) b →
      ∀ v ψ : H1Function (cube x t), IsDivFormWeakSolutionOn η (cube x t) v g →
        IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (cube x t) ψ (g - b) →
      ∀ τ : ℝ, (τ = s / 8 ∨ τ = 1 / 16 ∧ g = 0) → ∀ δ : ℝ, 0 < δ →
        ∃ h : H1Function (cube x t), IsWeaklyHarmonicOn (cube x t) h ∧
          ((∃ w : H10Function (cube x t), w.toH1Function.toFun =ᵐ[volume.restrict (cube x t)]
              fun y ↦ v.toFun y - ψ.toFun y) → h = 0) ∧
          (3 : ℝ) ^ (-t) * normalizedL2On (cube x t)
              (fun y ↦ v.toFun y - ψ.toFun y - h.toFun y) ≤
            C * (foError τ σ x t η * foEnergy σ ν (cube x t) v.grad +
              foError τ σ x t η * (1 + foError τ σ x t η) * foForcing σ s x t g +
              foNegForcing σ x t b + δ) := by
  obtain ⟨C₀, hC₀, Hsplit⟩ := AnomalousScaling.TwoLevel.exists_chain_harmonic_split d hd hs hs8
  obtain ⟨Cc, hCc, Hc⟩ := fo_constant d
  refine ⟨C₀ + Cc, add_pos hC₀ hCc, ?_⟩
  intro x t η hη ν hν hsymm σ hσ g b hg hfin hb v ψ hv hψ τ hτ δ hδ
  obtain ⟨hdom, hne, htop, -⟩ := compare_cube_domain x t
  have : IsFiniteMeasure (volume.restrict (cube x t)) := isFiniteMeasure_restrict.2 htop
  have hτ0 : 0 < τ := by
    rcases hτ with h | ⟨h, -⟩ <;> rw [h]
    · exact div_pos hs (by norm_num)
    · norm_num
  have h8 : 0 < s / 8 := div_pos hs (by norm_num)
  set ε := foError τ σ x t η with hε
  set e := foEnergy σ ν (cube x t) v.grad with he
  set f := foForcing σ s x t g with hf
  set q := foNegForcing σ x t b with hq
  have hε0 : 0 ≤ ε := foError_nonneg hτ0 ..
  have he0 : 0 ≤ e := foEnergy_nonneg ..
  have hf0 : 0 ≤ f := foForcing_nonneg hσ.le ..
  have hq0 : 0 ≤ q := foNegForcing_nonneg hσ.le ..
  -- the constant-coefficient correction
  obtain ⟨Z, hZ⟩ := compare_exists_dirichlet hdom hne (const_isUniformlyElliptic hσ _) hb
  have hψZ : IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (cube x t)
      (ψ + Z.toH1Function) g :=
    foProp_laplacian_add (hg.sub hb) hb hψ hZ fun y ↦ sub_add_cancel _ _
  -- a shift whose error is close to the infimum
  set P : ℝ → ℝ := fun r ↦ (ε + r) * e + (ε + r) * (1 + (ε + r)) * f with hP
  have hPc : Continuous P := by
    rw [hP]
    fun_prop
  obtain ⟨r, hr, hr0⟩ : ∃ r : ℝ, P r < P 0 + δ ∧ 0 < r := by
    have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), P r < P 0 + δ :=
      ((hPc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_lt_const
        (lt_add_of_pos_right _ hδ)
    exact (h.and self_mem_nhdsWithin).exists
  obtain ⟨H, hH, hE⟩ := exists_homogErrorS_lt_of_foError_lt
    (show foError τ σ x t η < ε + r from lt_add_of_pos_right _ hr0)
  set a : CoeffField d := fun y ↦ η y - H with ha
  have hH' : matTranspose (-H) = -(-H) :=
    (Matrix.transpose_neg H).trans (congrArg Neg.neg hH)
  have hael : IsUniformlyElliptic (cube x t) a := by
    simpa only [ha, sub_eq_add_neg] using hη.add_constant_skew hH'
  have hasymm : ∀ᵐ y ∂volume.restrict (cube x t), symmPart (a y) = ν • (1 : Mat d) := by
    refine hsymm.mono fun y hy ↦ Eq.trans ?_ hy
    have h : ∀ i j, H j i = -H i j := fun i j ↦ congrFun (congrFun hH i) j
    ext i j
    simp only [ha, symmPart, Matrix.sub_apply, h i j]
    ring
  obtain ⟨h, hharm, hzero, hbound⟩ := Hsplit x t a hael ν hν hasymm σ hσ 0
    ⟨0, .of_forall fun _ ↦ rfl⟩ g 0 hg hfin MemLp.zero v (ψ + Z.toH1Function)
    (isDivFormWeakSolutionOn_sub_const_skew hdom hη hH hv) (by rwa [sub_zero])
  have hfun : (fun y ↦ v.toFun y - (0 : H1Function (cube x t)).toFun y -
        (ψ + Z.toH1Function).toFun y - h.toFun y) =
      fun y ↦ v.toFun y - ψ.toFun y - h.toFun y - Z.toH1Function.toFun y := funext fun y ↦ by
    simp only [H1Function.zero_toFun, H1Function.add_toFun, Pi.zero_apply]
    ring
  have hG2 : normalizedL2On (cube x t) (fun y ↦ vecNorm ((0 : Vec d → Vec d) y)) = 0 := by
    have h0 : vecNorm (0 : Vec d) = 0 := by
      refine (pow_eq_zero_iff two_ne_zero).1 ?_
      rw [vecNorm_sq_eq_vecNormSq]
      simp [vecNormSq, vecDot]
    simp [normalizedL2On, volumeAverage, h0]
  rw [hfun, hG2, mul_zero, add_zero] at hbound
  set E₁ := homogErrorS (1 / 16) 1 x t a σ with hE₁
  set E₂ := homogErrorS (s / 8) 1 x t a σ with hE₂
  have hE₁0 : 0 ≤ E₁ := homogErrorS_nonneg (by norm_num) ..
  have hE₂0 : 0 ≤ E₂ := homogErrorS_nonneg h8 ..
  have hX : E₁ * e + E₂ * (1 + E₂) * f ≤ P r := by
    rcases hτ with h | ⟨h, hg0⟩
    · have h2 : E₂ ≤ ε + r := by rw [hE₂, ← h]; exact hE.le
      have h1 : E₁ ≤ ε + r :=
        (homogErrorS_antitone h8 (by linarith only [hs8]) ..).trans h2
      exact add_le_add (mul_le_mul_of_nonneg_right h1 he0)
        (mul_le_mul_of_nonneg_right (mul_le_mul h2 (by linarith only [h2])
          (by linarith only [hE₂0]) (by linarith only [hε0, hr0])) hf0)
    · have h1 : E₁ ≤ ε + r := by rw [hE₁, ← h]; exact hE.le
      have hfz : f = 0 := by
        simp [hf, hg0, foForcing, fracSeminorm, vecNormSq, vecDot]
      simp only [hP, hfz, mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_right h1 he0
  have hmain : (3 : ℝ) ^ (-t) * normalizedL2On (cube x t)
      (fun y ↦ v.toFun y - ψ.toFun y - h.toFun y - Z.toH1Function.toFun y) ≤
        C₀ * (E₁ * e + E₂ * (1 + E₂) * f) := by
    refine hbound.trans_eq ?_
    rw [he, hf, foEnergy, foForcing]
    simp only [normalizedL2On, vecNorm_sq_eq_vecNormSq]
    ring
  refine ⟨h, hharm, ?_, ?_⟩
  · rintro ⟨w, hw⟩
    refine hzero ⟨w - Z, ?_⟩
    filter_upwards [hw] with y hy
    change (w.toH1Function - Z.toH1Function).toFun y = _
    simp only [H1Function.sub_toFun, H1Function.zero_toFun, H1Function.add_toFun, Pi.zero_apply,
      hy]
    ring
  have hr1 : MemLp (fun y ↦ v.toFun y - ψ.toFun y - h.toFun y - Z.toH1Function.toFun y) 2
      (volume.restrict (cube x t)) :=
    ((v.memL2.sub ψ.memL2).sub h.memL2).sub Z.toH1Function.memL2
  have htri := normalizedL2On_add_le hr1 Z.toH1Function.memL2
  simp only [sub_add_cancel] at htri
  have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ (-t) := zpow_nonneg zero_le_three _
  have hZb := Hc x t σ hσ b hb Z hZ
  have hP0 : P 0 = ε * e + ε * (1 + ε) * f := by simp only [hP, add_zero]
  have hP00 : 0 ≤ ε * e + ε * (1 + ε) * f :=
    add_nonneg (mul_nonneg hε0 he0) (mul_nonneg (mul_nonneg hε0 (by linarith only [hε0])) hf0)
  refine (mul_le_mul_of_nonneg_left htri h3).trans ?_
  rw [mul_add]
  refine (add_le_add (hmain.trans (mul_le_mul_of_nonneg_left (hX.trans (hP0 ▸ hr.le)) hC₀.le))
    hZb).trans ?_
  have h1 := mul_nonneg hC₀.le hq0
  have h2 := mul_nonneg hCc.le (add_nonneg hP00 hδ.le)
  linarith only [h1, h2]

end AnomalousScaling.FirstOrder
