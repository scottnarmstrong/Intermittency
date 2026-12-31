module

public import AnomalousScaling.FirstOrder.Defs.Quantities
public import AnomalousScaling.FirstOrder.Defs.Lattice
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Root.Defs.Shell
public import AnomalousScaling.TwoLevel.Defs.Partition
public import Algsuperdiff.Section4.Support.Dirichlet
import AnomalousScaling.FirstOrder.Defs.Input
import AnomalousScaling.FirstOrder.OneShell3.Tools
import AnomalousScaling.FirstOrder.Shell.Forcing
import AnomalousScaling.FirstOrder.Shell.Whole
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.Flux
import AnomalousScaling.TwoLevel.B12.ShellResponse
import AnomalousScaling.TwoLevel.B3.Equations
import AnomalousScaling.TwoLevel.ChainA.Boxes
import AnomalousScaling.TwoLevel.ChainB.Cells
import AnomalousScaling.TwoLevel.ChainB.Identity
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderExistence

/-!
# The two differences of Step 3

AZ proof of Proposition `p.oneshell`(b), Step 3 (`sections/13-first-order.tex:332-352`): the
equation and the forcing amplitude of the difference `u - u'` of the solutions of two fields which
differ by a shell, the equation of `ψ` with the conductivity `σ`, and the elementary estimates of
the terms of `(e.fo.sum)`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.Schauder (integral_vecDot_add_split)
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg)
open AnomalousScaling.TwoLevel (partitionForcing)
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

private theorem os3_amplitude_mono {σ s θ θ' : ℝ} {x : Vec d} {t k : ℤ} {g : Vec d → Vec d}
    (h : HasFoAmplitude σ s θ x t k g) (hθ : θ ≤ θ') : HasFoAmplitude σ s θ' x t k g :=
  ⟨h.1, h.2.1, h.2.2.1.trans hθ, fun hk ↦ (h.2.2.2 hk).trans hθ⟩

theorem os3_norm_smul (c : ℝ) (U : Set (Vec d)) (G : Vec d → Vec d) :
    normalizedL2On U (fun y ↦ vecNorm (c • G y)) =
      |c| * normalizedL2On U fun y ↦ vecNorm (G y) := by
  have h : (fun y ↦ vecNorm (c • G y)) = fun y ↦ |c| * vecNorm (G y) := by
    funext y
    change ‖c • (WithLp.toLp 2 (G y) : EuclideanSpace ℝ (Fin d))‖ = _
    rw [norm_smul, Real.norm_eq_abs]
    rfl
  rw [h, normalizedL2On_const_mul, abs_abs]

/-- Linearity of the pairing of a forcing with a test gradient. -/
theorem os3_pair_sub {U : Set (Vec d)} {F G : Vec d → Vec d} (hF : MemVectorL2 U F)
    (hG : MemVectorL2 U G) (φ : H10Function U) :
    ∫ x in U, vecDot (F x - G x) (φ.toH1Function.grad x) =
      (∫ x in U, vecDot (F x) (φ.toH1Function.grad x)) -
        ∫ x in U, vecDot (G x) (φ.toH1Function.grad x) :=
  eq_sub_of_add_eq (integral_vecDot_add_split (H := F) (MemLp.sub hF hG) hG
    (fun x ↦ (sub_add_cancel (F x) (G x)).symm) φ).symm

theorem os3_shellSize_mono {σ : ℝ} (hσ : 0 < σ) (k : ℤ) (I : ShellField d)
    {y x₀ : Vec d} {t m : ℤ} (h : cube y t ⊆ cube x₀ m) :
    σ⁻¹ * (Root.shellSize 0 k (foNbhd k (cube y t)) I).toReal ≤
      σ⁻¹ * (Root.shellSize 0 k (foNbhd k (cube x₀ m)) I).toReal := by
  refine mul_le_mul_of_nonneg_left (ENNReal.toReal_mono
    (AnomalousScaling.TwoLevel.chain_shellSize_enlarged k I (AnomalousScaling.TwoLevel.isBox_cube x₀ m).isBounded).1 ?_)
    (inv_nonneg.2 hσ.le)
  exact mul_le_mul' le_rfl (biSup_mono fun p hp ↦ Set.add_subset_add_right h hp)

/-- The difference of the solutions of two fields which differ by `J - J'`, both with boundary
datum `ℓ_ξ`, is in `H¹₀` and solves the first equation with forcing `𝔊_J(v) - 𝔊_{J'}(v)`. -/
theorem os3_difference {x₀ : Vec d} {m k : ℤ} {α β : CoeffField d}
    (hα : IsUniformlyElliptic (cube x₀ m) α) (hβ : IsUniformlyElliptic (cube x₀ m) β)
    {J J' : ShellField d} (hαβ : ∀ y, α y = β y + (J y - J' y)) {ξ : Vec d}
    {u v : H1Function (cube x₀ m)} (hu : IsDivFormWeakSolutionOn α (cube x₀ m) u 0)
    (hv : IsDivFormWeakSolutionOn β (cube x₀ m) v 0)
    (hub : ∃ z : H10Function (cube x₀ m), z.toH1Function.toFun
      =ᵐ[volume.restrict (cube x₀ m)] fun y ↦ u.toFun y - vecDot ξ y)
    (hvb : ∃ z : H10Function (cube x₀ m), z.toH1Function.toFun
      =ᵐ[volume.restrict (cube x₀ m)] fun y ↦ v.toFun y - vecDot ξ y) :
    ∃ δ : H10Function (cube x₀ m),
      δ.toH1Function.toFun =ᵐ[volume.restrict (cube x₀ m)] (fun y ↦ u.toFun y - v.toFun y) ∧
      IsDivFormWeakSolutionOn α (cube x₀ m) δ.toH1Function (fun y ↦
        partitionForcing J k x₀ m v.toFun y - partitionForcing J' k x₀ m v.toFun y) := by
  obtain ⟨zu, hzu⟩ := hub
  obtain ⟨zv, hzv⟩ := hvb
  have hδ : (zu - zv).toH1Function.toFun
      =ᵐ[volume.restrict (cube x₀ m)] (u - v).toFun := by
    filter_upwards [hzu, hzv] with y h1 h2
    change zu.toH1Function.toFun y + (-1 : ℝ) * zv.toH1Function.toFun y = _
    rw [h1, h2, H1Function.sub_toFun]
    ring
  refine ⟨zu - zv, hδ.trans (Filter.Eventually.of_forall fun y ↦ by rw [H1Function.sub_toFun]),
    fun φ ↦ ?_⟩
  have hgrad := Homogenization.Book.Ch03.H1Function.grad_ae_eq_of_toFun_ae_eq
    (compare_cube_domain x₀ m).1.isOpen hδ
  have hfu := compare_memVectorL2_flux hα u.grad_memVectorL2
  have hfv := compare_memVectorL2_flux hα v.grad_memVectorL2
  have hfv' := compare_memVectorL2_flux hβ v.grad_memVectorL2
  have hJv := AnomalousScaling.TwoLevel.memLp_twoLevel_shell_mulVec J v.grad_memVectorL2
  have hJ'v := AnomalousScaling.TwoLevel.memLp_twoLevel_shell_mulVec J' v.grad_memVectorL2
  have hG : ∀ I : ShellField d, MemVectorL2 (cube x₀ m) (partitionForcing I k x₀ m v.toFun) :=
    fun I ↦ AnomalousScaling.TwoLevel.chain_memVectorL2_forcing I k
      (compare_cube_domain x₀ m).1.isOpen.measurableSet subset_rfl v.memL2
  have h0 : ∀ (a : CoeffField d) (w : H1Function (cube x₀ m)),
      IsDivFormWeakSolutionOn a (cube x₀ m) w 0 →
      ∫ y in cube x₀ m, vecDot (matVecMul (a y) (w.grad y)) (φ.toH1Function.grad y) = 0 :=
    fun a w h ↦ by
      refine (h φ).trans ?_
      simp [vecDot]
  have e1 : ∫ y in cube x₀ m,
        vecDot (matVecMul (α y) ((zu - zv).toH1Function.grad y)) (φ.toH1Function.grad y) =
      ∫ y in cube x₀ m, vecDot (matVecMul (α y) (u.grad y) - matVecMul (α y) (v.grad y))
        (φ.toH1Function.grad y) := by
    refine integral_congr_ae (hgrad.mono fun y hy ↦ ?_)
    have hm : matVecMul (α y) (u.grad y - v.grad y) =
        matVecMul (α y) (u.grad y) - matVecMul (α y) (v.grad y) := Matrix.mulVec_sub _ _ _
    simp only [hy, H1Function.sub_grad]
    rw [← hm]
  have e2 : ∀ y, matVecMul (α y) (v.grad y) = matVecMul (β y) (v.grad y) +
      (matVecMul (J y) (v.grad y) - matVecMul (J' y) (v.grad y)) := fun y ↦ by
    rw [hαβ]
    exact (Matrix.add_mulVec _ _ _).trans (congrArg _ (Matrix.sub_mulVec _ _ _))
  have hJsub : MemVectorL2 (cube x₀ m)
      (fun y ↦ matVecMul (J y) (v.grad y) - matVecMul (J' y) (v.grad y)) := MemLp.sub hJv hJ'v
  rw [e1, os3_pair_sub hfu hfv, h0 α u hu, zero_sub,
    integral_vecDot_add_split hfv' hJsub e2, h0 β v hv, zero_add, os3_pair_sub hJv hJ'v,
    os3_pair_sub (hG J) (hG J'), (AnomalousScaling.TwoLevel.two_chain_forcing_div J k x₀ m v φ).1,
    (AnomalousScaling.TwoLevel.two_chain_forcing_div J' k x₀ m v φ).1]

/-- The amplitude of the forcing `𝔊_I(v) - 𝔊_{I'}(v)` from the oscillations of `v`. -/
theorem os3_amplitude (d : ℕ) [NeZero d] {s : ℝ} (hs : 0 < s) (hs2 : s ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : Vec d) (m k L' : ℤ), k ≤ m → ∀ σ : ℝ, 0 < σ →
      ∀ (I I' : ShellField d) (B : ℝ),
      σ⁻¹ * (Root.shellSize 0 k (foNbhd k (cube x₀ m)) I).toReal ≤ B →
      σ⁻¹ * (Root.shellSize 0 k (foNbhd k (cube x₀ m)) I').toReal ≤ B →
      ∀ (v : H1Function (cube x₀ m)) (b : ℝ), 0 ≤ b →
      foBbar s x₀ m k v.toFun ≤ ENNReal.ofReal b →
      (∀ y l, IsFoInner 3 L' x₀ m y l → foB s x₀ m k y l v.toFun ≤ ENNReal.ofReal b) →
      let g := fun y ↦
        partitionForcing I k x₀ m v.toFun y - partitionForcing I' k x₀ m v.toFun y
      HasFoAmplitude σ s (C * B * b) x₀ m k g ∧
        ∀ y l, IsFoInner 3 L' x₀ m y l → HasFoAmplitude σ s (C * B * b) y l k g := by
  obtain ⟨Cc, hCc, Hc⟩ := fo_shell_forcing_cube d hs hs2
  obtain ⟨Cw, hCw, Hw⟩ := fo_shell_forcing_whole d hs hs2
  refine ⟨8 * (Cw + Cc), by positivity, ?_⟩
  intro x₀ m k L' hkm σ hσ I I' B hI hI' v b hb hbar hinner g
  have hB0 : 0 ≤ B := (mul_nonneg (inv_nonneg.2 hσ.le) ENNReal.toReal_nonneg).trans hI
  set θ₀ : ℝ := (Cw + Cc) * B * b with hθ₀
  have hθθ : 8 * (Cw + Cc) * B * b = 4 * (θ₀ + θ₀) := by rw [hθ₀]; ring
  have hle : ∀ (c S b' : ℝ), 0 ≤ c → c ≤ Cw + Cc → 0 ≤ S → σ⁻¹ * S ≤ B → 0 ≤ b' → b' ≤ b →
      c * σ⁻¹ * S * b' ≤ θ₀ := fun c S b' hc hcC hS hSB hb' hbC ↦ by
    rw [mul_assoc c, hθ₀]
    exact mul_le_mul (mul_le_mul hcC hSB (mul_nonneg (inv_nonneg.2 hσ.le) hS)
      (add_nonneg hCw.le hCc.le)) hbC hb' (mul_nonneg (add_nonneg hCw.le hCc.le) hB0)
  have hbarR : (foBbar s x₀ m k v.toFun).toReal ≤ b := ENNReal.toReal_le_of_le_ofReal hb hbar
  have hW : ∀ I₀ : ShellField d,
      σ⁻¹ * (Root.shellSize 0 k (foNbhd k (cube x₀ m)) I₀).toReal ≤ B →
      HasFoAmplitude σ s θ₀ x₀ m k (partitionForcing I₀ k x₀ m v.toFun) := fun I₀ h₀ ↦
    os3_amplitude_mono (Hw x₀ m k hkm v I₀ σ hσ)
      (hle _ _ _ hCw.le (le_add_of_nonneg_right hCc.le) ENNReal.toReal_nonneg h₀
        ENNReal.toReal_nonneg hbarR)
  rw [hθθ]
  refine ⟨os3_amplitude_sub hσ (hW I hI) (hW I' hI'), fun y l hyl ↦ ?_⟩
  have hyV : cube y l ⊆ cube x₀ m := hyl.1.2.2.2
  have hC : ∀ I₀ : ShellField d,
      σ⁻¹ * (Root.shellSize 0 k (foNbhd k (cube x₀ m)) I₀).toReal ≤ B →
      HasFoAmplitude σ s θ₀ y l k (partitionForcing I₀ k x₀ m v.toFun) := fun I₀ h₀ ↦
    os3_amplitude_mono (Hc x₀ m k hkm v I₀ σ hσ y l hyV).2
      (hle _ _ _ hCc.le (le_add_of_nonneg_left hCw.le) ENNReal.toReal_nonneg
        ((os3_shellSize_mono hσ k I₀ hyV).trans h₀) ENNReal.toReal_nonneg
        (ENNReal.toReal_le_of_le_ofReal hb (hinner y l hyl)))
  exact os3_amplitude_sub hσ (hC I hI) (hC I' hI')

/-- The equation of `ψ` rewritten with the conductivity `σ`. -/
theorem os3_psi_equation {x₀ : Vec d} {m k : ℤ} {J J' : ShellField d} {σ σL : ℝ}
    {ξ : Vec d} {ψ : H10Function (cube x₀ m)}
    (hψ : IsDivFormWeakSolutionOn (fun _ ↦ σL • (1 : Mat d)) (cube x₀ m) ψ.toH1Function
      (fun y ↦ matVecMul (J y - J' y) ξ)) :
    IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (cube x₀ m) ψ.toH1Function
      (fun y ↦ (partitionForcing J k x₀ m (fun y ↦ vecDot ξ y) y -
        partitionForcing J' k x₀ m (fun y ↦ vecDot ξ y) y) +
          (σL - σ) • ψ.toH1Function.grad y) := by
  intro w
  set ℓ : H1Function (cube x₀ m) := AnomalousScaling.TwoLevel.twoRemAffine x₀ m ξ with hℓ
  have hℓf : ℓ.toFun = fun y ↦ vecDot ξ y := AnomalousScaling.TwoLevel.twoRemAffine_toFun x₀ m ξ
  have hℓg : ℓ.grad = fun _ ↦ ξ := AnomalousScaling.TwoLevel.twoRemAffine_grad x₀ m ξ
  have hG : ∀ I : ShellField d,
      MemVectorL2 (cube x₀ m) (partitionForcing I k x₀ m fun y ↦ vecDot ξ y) := fun I ↦
    AnomalousScaling.TwoLevel.chain_memVectorL2_forcing I k
      (compare_cube_domain x₀ m).1.isOpen.measurableSet subset_rfl (hℓf ▸ ℓ.memL2)
  have hJξ : ∀ I : ShellField d, MemVectorL2 (cube x₀ m) (fun y ↦ matVecMul (I y) ξ) :=
    fun I ↦ by
      have := AnomalousScaling.TwoLevel.memLp_twoLevel_shell_mulVec I ℓ.grad_memVectorL2
      rwa [hℓg] at this
  have hpair : ∀ I : ShellField d,
      ∫ y in cube x₀ m, vecDot (matVecMul (I y) ξ) (w.toH1Function.grad y) =
        ∫ y in cube x₀ m, vecDot (partitionForcing I k x₀ m (fun y ↦ vecDot ξ y) y)
          (w.toH1Function.grad y) := fun I ↦ by
    have h := (AnomalousScaling.TwoLevel.two_chain_forcing_div I k x₀ m ℓ w).1
    rwa [hℓf, hℓg] at h
  have hσψ : ∀ c : ℝ,
      ∫ y in cube x₀ m, vecDot (matVecMul (c • (1 : Mat d)) (ψ.toH1Function.grad y))
          (w.toH1Function.grad y) =
        c * ∫ y in cube x₀ m, vecDot (ψ.toH1Function.grad y) (w.toH1Function.grad y) :=
    fun c ↦ by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      have hm : matVecMul (c • (1 : Mat d)) (ψ.toH1Function.grad y) =
          c • ψ.toH1Function.grad y :=
        (Matrix.smul_mulVec _ _ _).trans (congrArg (c • ·) (Matrix.one_mulVec _))
      simp only [hm, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hsplit : ∫ y in cube x₀ m, vecDot (matVecMul (J y - J' y) ξ) (w.toH1Function.grad y) =
      (∫ y in cube x₀ m, vecDot (matVecMul (J y) ξ) (w.toH1Function.grad y)) -
        ∫ y in cube x₀ m, vecDot (matVecMul (J' y) ξ) (w.toH1Function.grad y) := by
    rw [← os3_pair_sub (hJξ J) (hJξ J')]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    exact congrArg (fun v ↦ vecDot v (w.toH1Function.grad y)) (Matrix.sub_mulVec _ _ _)
  have hψ' := hψ w
  rw [hσψ, hsplit, hpair, hpair, ← os3_pair_sub (hG J) (hG J')] at hψ'
  have hGl : MemVectorL2 (cube x₀ m)
      (fun y ↦ partitionForcing J k x₀ m (fun y ↦ vecDot ξ y) y -
        partitionForcing J' k x₀ m (fun y ↦ vecDot ξ y) y) := MemLp.sub (hG J) (hG J')
  have hS : MemVectorL2 (cube x₀ m) (fun y ↦ (σL - σ) • ψ.toH1Function.grad y) :=
    ψ.toH1Function.grad_memVectorL2.const_smul (σL - σ)
  have hS' : ∫ y in cube x₀ m,
        vecDot ((σL - σ) • ψ.toH1Function.grad y) (w.toH1Function.grad y) =
      (σL - σ) * ∫ y in cube x₀ m,
        vecDot (ψ.toH1Function.grad y) (w.toH1Function.grad y) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [hσψ, integral_vecDot_add_split hGl hS (fun _ ↦ rfl), hS']
  linear_combination hψ'

/-- The triangle inequality for `𝗊` on the split bracket of `13:346-349`. -/
theorem os3_bracket [NeZero d] {σ : ℝ} (hσ : 0 < σ) (x : Vec d) (t : ℤ)
    {a₁ a₂ a₃ a₄ G S : Vec d → Vec d} (h1 : MemVectorL2 (cube x t) a₁)
    (h2 : MemVectorL2 (cube x t) a₂) (h3 : MemVectorL2 (cube x t) a₃)
    (h4 : MemVectorL2 (cube x t) a₄) (hG : MemVectorL2 (cube x t) G)
    (hS : MemVectorL2 (cube x t) S) :
    foNegForcing σ x t (fun y ↦ ((a₁ y - a₂ y) - (a₃ y - a₄ y)) - (G y - -S y)) ≤
      (foNegForcing σ x t a₁ + foNegForcing σ x t a₂ + foNegForcing σ x t a₃ +
          foNegForcing σ x t a₄) +
        2 * (σ⁻¹ * normalizedL2On (cube x t) (fun y ↦ vecNorm (G y))) +
        2 * (σ⁻¹ * normalizedL2On (cube x t) (fun y ↦ vecNorm (S y))) := by
  have hT : MemVectorL2 (cube x t) (fun y ↦ -S y) := MemLp.neg hS
  have h12 : MemVectorL2 (cube x t) (fun y ↦ a₁ y - a₂ y) := MemLp.sub h1 h2
  have h34 : MemVectorL2 (cube x t) (fun y ↦ a₃ y - a₄ y) := MemLp.sub h3 h4
  have hbr : MemVectorL2 (cube x t) (fun y ↦ (a₁ y - a₂ y) - (a₃ y - a₄ y)) :=
    MemLp.sub h12 h34
  have hGT : MemVectorL2 (cube x t) (fun y ↦ G y - -S y) := MemLp.sub hG hT
  have hq1 := os3_negForcing_sub_le hσ x t h1 h2
  have hq2 := os3_negForcing_sub_le hσ x t h3 h4
  have hq3 := os3_negForcing_sub_le hσ x t h12 h34
  have hq4 := os3_negForcing_sub_le hσ x t hbr hGT
  have hq5 := foNegForcing_le hσ x t hGT
  have hn5 := mul_le_mul_of_nonneg_left (os3_normalizedL2On_vecNorm_sub_le hG hT)
    (show 0 ≤ 2 * σ⁻¹ from mul_nonneg zero_le_two (inv_nonneg.2 hσ.le))
  have hneg : (fun y ↦ vecNorm (-S y)) = fun y ↦ vecNorm (S y) := by
    funext y
    exact norm_neg (WithLp.toLp 2 (S y) : EuclideanSpace ℝ (Fin d))
  rw [hneg] at hn5
  linarith only [hq1, hq2, hq3, hq4, hq5, hn5]

/-- `𝗊(U; P₁ - P₂ - S)` by the `L²` norms. -/
theorem os3_negForcing_pair [NeZero d] {σ : ℝ} (hσ : 0 < σ) (x : Vec d) (t : ℤ)
    {P₁ P₂ S : Vec d → Vec d} (h1 : MemVectorL2 (cube x t) P₁)
    (h2 : MemVectorL2 (cube x t) P₂) (hS : MemVectorL2 (cube x t) S) :
    foNegForcing σ x t (fun y ↦ (P₁ y - P₂ y) - S y) ≤
      2 * (σ⁻¹ * normalizedL2On (cube x t) (fun y ↦ vecNorm (P₁ y))) +
        2 * (σ⁻¹ * normalizedL2On (cube x t) (fun y ↦ vecNorm (P₂ y))) +
        2 * (σ⁻¹ * normalizedL2On (cube x t) (fun y ↦ vecNorm (S y))) := by
  have h12 : MemVectorL2 (cube x t) (fun y ↦ P₁ y - P₂ y) := MemLp.sub h1 h2
  have hb : MemVectorL2 (cube x t) (fun y ↦ (P₁ y - P₂ y) - S y) := MemLp.sub h12 hS
  have h5 := foNegForcing_le hσ x t hb
  have h7 := (os3_normalizedL2On_vecNorm_sub_le h12 hS).trans
    (add_le_add (os3_normalizedL2On_vecNorm_sub_le h1 h2) le_rfl)
  have h9 := mul_le_mul_of_nonneg_left h7
    (show 0 ≤ 2 * σ⁻¹ from mul_nonneg zero_le_two (inv_nonneg.2 hσ.le))
  linarith only [h5, h9]

/-- `𝖿(U;g) ≤ 3γ^{-1/128} θ` for a forcing of amplitude `θ` on a cube of scale `≤ m`. -/
theorem os3_forcing_le {κ γ s σ θ : ℝ} {h Nstar j : ℕ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hκ1 : κ ≤ 1) (hh : (h : ℤ) = AnomalousScaling.blockLength κ γ) (hs : 0 ≤ s) (hσ : 0 < σ)
    (hN : j + 1 ≤ Nstar) (hsN : s * (128 * Nstar) ≤ 1) {L' m k t : ℤ}
    (hm : m - L' = (j + 1) * h) (hk : L' < k) (ht : t ≤ m) {y : Vec d} {g : Vec d → Vec d}
    (ha : HasFoAmplitude σ s θ y t k g) :
    foForcing σ s y t g ≤ 3 * γ ^ (-(1 / 128) : ℝ) * θ := by
  have h3 := fo_three_rpow_le (n := max (t - k) 0) hγ hγ1 hκ1 hh hs
    (show 1 ≤ Nstar by omega) hsN (by
      have : ((j : ℤ) + 1) * h ≤ Nstar * h :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (Nat.cast_nonneg _)
      exact max_le (by omega) (by positivity))
  have hcast : max ((t : ℝ) - k) 0 = ((max (t - k) 0 : ℤ) : ℝ) := by push_cast; rfl
  have h1 : (3 : ℝ) ^ (s * max ((t : ℝ) - k) 0) ≤ 3 * γ ^ (-(1 / 128) : ℝ) := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_).trans h3
    rw [hcast]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_two) hs
  have h2 : (3 : ℝ) ^ (-(s * max ((t : ℝ) - k) 0)) * foForcing σ s y t g ≤ θ :=
    (le_add_of_nonneg_left (mul_nonneg (inv_nonneg.2 hσ.le)
      (normalizedL2On_nonneg _ _))).trans ha.2.2.1
  have hθ0 : 0 ≤ θ := (mul_nonneg (Real.rpow_nonneg zero_le_three _)
    (foForcing_nonneg hσ.le ..)).trans h2
  rw [Real.rpow_neg zero_le_three,
    inv_mul_le_iff₀ (Real.rpow_pos_of_pos three_pos _)] at h2
  exact h2.trans (mul_le_mul_of_nonneg_right h1 hθ0)

/-- The energy and forcing terms of one cube. -/
theorem os3_term {ε e E f F : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (he : e ≤ E) (hf0 : 0 ≤ f)
    (hf : f ≤ F) : ε * e + ε * (1 + ε) * f ≤ ε * (E + 2 * F) := by
  have h2 : (1 + ε) * f ≤ 2 * F :=
    mul_le_mul (by linarith only [h1]) hf hf0 zero_le_two
  have h3 := mul_le_mul_of_nonneg_left h2 h0
  have h4 := mul_le_mul_of_nonneg_left he h0
  rw [mul_assoc ε (1 + ε), mul_add ε E]
  exact add_le_add h4 h3

/-- `‖𝔊_I(δ)‖ = ‖𝔊_I(u) - 𝔊_I(v)‖` for `δ = u - v` almost everywhere. -/
theorem os3_norm_forcing_sub (I : ShellField d) (k : ℤ) (x₀ : Vec d) (m : ℤ)
    {δ u v : Vec d → ℝ} (hu : IntegrableOn u (cube x₀ m)) (hv : IntegrableOn v (cube x₀ m))
    (hδ : δ =ᵐ[volume.restrict (cube x₀ m)] fun y ↦ u y - v y) :
    normalizedL2On (cube x₀ m) (fun y ↦ vecNorm
        (partitionForcing I k x₀ m u y - partitionForcing I k x₀ m v y)) =
      normalizedL2On (cube x₀ m) (fun y ↦ vecNorm (partitionForcing I k x₀ m δ y)) := by
  unfold normalizedL2On volumeAverage
  refine congrArg _ (congrArg _ (integral_congr_ae (hδ.mono fun y hy ↦ ?_)))
  have e : partitionForcing I k x₀ m δ y =
      partitionForcing I k x₀ m (fun y ↦ u y - v y) y := by
    refine tsum_congr fun w ↦ ?_
    have havg : volumeAverage (cube (latticePt k w) (k + 1) ∩ cube x₀ m) δ =
        volumeAverage (cube (latticePt k w) (k + 1) ∩ cube x₀ m) (fun y ↦ u y - v y) := by
      unfold volumeAverage
      rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right hδ)]
    rw [havg, hy]
  simp only [e, os3_partitionForcing_sub I k x₀ m hu hv y]

/-- The collection of the amplitude terms. -/
theorem os3_collect {Cg Cw Cc K B x ς γ' h j : ℝ} (hCg : 0 ≤ Cg) (hCw : 0 ≤ Cw)
    (hCc : 0 ≤ Cc) (hK : 0 ≤ K) (hB : 0 ≤ B) (hx : 0 ≤ x) (hς : 0 ≤ ς) (hγ : 1 ≤ γ')
    (hh : 1 ≤ h) (hj : 0 ≤ j) :
    ς * (Cg * (K * B * x)) + ς * (6 * γ' * (K * B * x)) +
        2 * (Cw * B * (Cg * (K * B * x))) +
        ς * (Cg * (K * B * x) * h * (1 + γ' * ς) + 6 * γ' * (K * B * x)) +
        (j + 1) * h * (4 * (Cc * B * (Cg * x * ς))) ≤
      (2 * Cg * K + 12 * K + 2 * Cw * Cg * K + 4 * Cc * Cg * (j + 1)) *
        (B * x * h * γ' * (1 + γ' * ς) * (ς + B)) := by
  set M : ℝ := B * x * h * γ' * (1 + γ' * ς) * (ς + B) with hM
  set p : ℝ := h * γ' * (1 + γ' * ς) with hp
  have hγ0 : 0 ≤ γ' := zero_le_one.trans hγ
  have hh0 : 0 ≤ h := zero_le_one.trans hh
  have hq1 : 1 ≤ 1 + γ' * ς := le_add_of_nonneg_right (mul_nonneg hγ0 hς)
  have hγp : γ' ≤ p := (le_mul_of_one_le_left hγ0 hh).trans
    (le_mul_of_one_le_right (mul_nonneg hh0 hγ0) hq1)
  have hhp : h * (1 + γ' * ς) ≤ p :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hh0 hγ) (zero_le_one.trans hq1)
  have hhp' : h ≤ p := (le_mul_of_one_le_right hh0 hq1).trans hhp
  have hBx : 0 ≤ B * x := mul_nonneg hB hx
  have hMp : M = B * x * (p * (ς + B)) := by rw [hM, hp]; ring
  have hmono : ∀ a c : ℝ, 0 ≤ c → a ≤ p → c ≤ ς + B → B * x * (a * c) ≤ M :=
    fun a c hc ha hcs ↦ hMp ▸ mul_le_mul_of_nonneg_left
      (mul_le_mul ha hcs hc (hγ0.trans hγp)) hBx
  have hςB : ς ≤ ς + B := le_add_of_nonneg_right hB
  have m1 := hmono 1 ς hς (hγ.trans hγp) hςB
  have m2 := hmono γ' ς hς hγp hςB
  have m3 := hmono 1 B hB (hγ.trans hγp) (le_add_of_nonneg_left hς)
  have m4 := hmono (h * (1 + γ' * ς)) ς hς hhp hςB
  have m5 := hmono h ς hς hhp' hςB
  rw [one_mul] at m1 m3
  have t1 := mul_le_mul_of_nonneg_left m1 (mul_nonneg hCg hK)
  have t2 := mul_le_mul_of_nonneg_left m2 (show 0 ≤ 12 * K by positivity)
  have t3 := mul_le_mul_of_nonneg_left m3 (show 0 ≤ 2 * Cw * Cg * K by positivity)
  have t4 := mul_le_mul_of_nonneg_left m4 (mul_nonneg hCg hK)
  have t5 := mul_le_mul_of_nonneg_left m5 (show 0 ≤ 4 * Cc * Cg * (j + 1) by positivity)
  linarith only [t1, t2, t3, t4, t5]

end AnomalousScaling.FirstOrder
