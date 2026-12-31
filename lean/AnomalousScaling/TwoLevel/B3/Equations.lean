module

public import AnomalousScaling.TwoLevel.B3.Chain
public import AnomalousScaling.Frozen.Defs.coeffField
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.Flux
import AnomalousScaling.TwoLevel.Defs.LinearSlope
import Homogenization.Ambient.ScalarMatrix
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderFreezing

/-!
# The data of the three chains

AZ proof of Theorem `t.two.level`(b), Step 3 (`sections/09-two-levels.tex:528-546`). The cubes of
the three chains carry the field `a_c` and `σ₀ = σ̄_c`. Here `d_Q` is written for each chain, and
the hypotheses of Lemma `l.two.chain`(c) are verified for
(1) `u₀ = u`, `ℓ₀ = ℓ_ξ`, `ψ₀ = ψ + ζ` on `D = □_m`;
(2) `u₀ = v`, `ℓ₀ = ℓ_{ξ'}`, `ψ₀ = ζ₁` on `W = W_z`;
(3) `u₀ = u - v`, `ℓ₀ = -ℓ_t`, `ψ₀ = ψ + ζ - ζ₁` on `W_z`, where `t = Tξ` and `ξ' = ξ + t`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open Algsuperdiff.Section4.Provider.ExcessDecay (isDivFormWeakSolutionOn_restrict)
open Algsuperdiff.Section4.Provider.Schauder (integral_vecDot_add_split)
open AnomalousScaling.Block (blkDefectR)

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

/-- `d_Q` on a cube `Q = y + □_j` of the chain (1) (`09:533`), in the domain `x + □_m`:
`u₀ = u`, `G₁ = 𝔊^F(u) + 𝔊^B(u)` and
`G₂ = 𝔊^F(f) + (1 - σ̄_c/σ̄_L) 𝔊^F(ℓ_ξ) + 𝔊^B(f - ψ)`, with `f = u - ℓ_ξ`. -/
@[expose] noncomputable def twoRemDOne [NeZero d] (s ν σc σL : ℝ) (ω : ℤ → ShellField d)
    (c L m : ℤ) (x ξ : Vec d) (u : H1Function (cube x m)) (ψ : Vec d → ℝ) (y : Vec d) (j : ℤ) :
    ℝ :=
  blkDefectR s σc ν y j (coeffField ν c ω) u.grad
    (partitionForcingBand ω c m x m u.toFun)
    fun p ↦ partitionForcingBand ω L m x m (fun q ↦ u.toFun q - vecDot ξ q) p +
      (1 - σc / σL) • partitionForcingBand ω L m x m (fun q ↦ vecDot ξ q) p +
      partitionForcingBand ω c L x m (fun q ↦ u.toFun q - vecDot ξ q - ψ q) p

/-- `d_Q` on a cube `Q = y + □_j` of the chain (2) (`09:535`), in the domain `W_z = z + □_L`:
`u₀ = v`, `G₁ = 𝔊^B(v)` and `G₂ = 𝔊^B(f_v)`, with `f_v = v - ℓ_{ξ'}`. -/
@[expose] noncomputable def twoRemDTwo [NeZero d] (s ν σc : ℝ) (ω : ℤ → ShellField d)
    (c L : ℤ) (z ξ' : Vec d) (v : H1Function (cube z L)) (y : Vec d) (j : ℤ) : ℝ :=
  blkDefectR s σc ν y j (coeffField ν c ω) v.grad
    (partitionForcingBand ω c L z L v.toFun)
    (partitionForcingBand ω c L z L fun q ↦ v.toFun q - vecDot ξ' q)

/-- `d_Q` on a cube `Q = V_j = y + □_j` of the chain (3) (`09:537-541`), in the domain
`W_z = z + □_L`: `u₀ = w = u - v`, `G₁ = 𝔊^B(w) + g` with `g = f_{m,L} (u - (u)_{W_z})`, and
`G₂ = 𝔊^B(f - f_v - ψ) + f_{m,L} (f - (f)_{V_j}) +
(1 - σ̄_c/σ̄_L) f_{m,L} (ℓ_ξ - (ℓ_ξ)_{V_j})`. The function `u` is the parent solution on `W_z`. -/
@[expose] noncomputable def twoRemDThree [NeZero d] (s ν σc σL : ℝ) (ω : ℤ → ShellField d)
    (c L m : ℤ) (z ξ t : Vec d) {U : Set (Vec d)} (u : H1Function U) (v : H1Function (cube z L))
    (ψ : Vec d → ℝ) (y : Vec d) (j : ℤ) : ℝ :=
  let f : Vec d → ℝ := fun q ↦ u.toFun q - vecDot ξ q
  blkDefectR s σc ν y j (coeffField ν c ω) (fun p ↦ u.grad p - v.grad p)
    (fun p ↦ partitionForcingBand ω c L z L (fun q ↦ u.toFun q - v.toFun q) p +
      (u.toFun p - volumeAverage (cube z L) u.toFun) • bandForcing ω m L p)
    fun p ↦ partitionForcingBand ω c L z L
        (fun q ↦ f q - (v.toFun q - vecDot (ξ + t) q) - ψ q) p +
      (f p - volumeAverage (cube y j) f) • bandForcing ω m L p +
      (1 - σc / σL) •
        (vecDot ξ p - volumeAverage (cube y j) fun q ↦ vecDot ξ q) • bandForcing ω m L p

/-- The affine function `ℓ_ξ` on a cube. -/
noncomputable def twoRemAffine (x : Vec d) (l : ℤ) (ξ : Vec d) : H1Function (cube x l) :=
  have : IsFiniteMeasure (volumeMeasureOn (cube x l)) :=
    (compare_cube_domain x l).1.isBoundedDomain.isFiniteMeasure_restrict_volume
  H1Function.affineOnIsSobolevRegularDomain (compare_cube_domain x l).1.isSobolevRegularDomain ξ

theorem twoRemAffine_toFun (x : Vec d) (l : ℤ) (ξ : Vec d) :
    (twoRemAffine x l ξ).toFun = fun p ↦ vecDot ξ p := by
  have : IsFiniteMeasure (volumeMeasureOn (cube x l)) :=
    (compare_cube_domain x l).1.isBoundedDomain.isFiniteMeasure_restrict_volume
  exact funext fun p ↦ H1Function.affineOnIsSobolevRegularDomain_apply
    (compare_cube_domain x l).1.isSobolevRegularDomain ξ p

theorem twoRemAffine_grad (x : Vec d) (l : ℤ) (ξ : Vec d) :
    (twoRemAffine x l ξ).grad = fun _ ↦ ξ := by
  have : IsFiniteMeasure (volumeMeasureOn (cube x l)) :=
    (compare_cube_domain x l).1.isBoundedDomain.isFiniteMeasure_restrict_volume
  exact funext fun p ↦ H1Function.affineOnIsSobolevRegularDomain_grad
    (compare_cube_domain x l).1.isSobolevRegularDomain ξ p

private theorem twoB3_pair_add {U : Set (Vec d)} {g h : Vec d → Vec d} (hg : MemVectorL2 U g)
    (hh : MemVectorL2 U h) (φ : H10Function U) :
    ∫ p in U, vecDot (g p + h p) (φ.toH1Function.grad p) =
      (∫ p in U, vecDot (g p) (φ.toH1Function.grad p)) +
        ∫ p in U, vecDot (h p) (φ.toH1Function.grad p) :=
  integral_vecDot_add_split (H := fun p ↦ g p + h p) hg hh (fun _ ↦ rfl) φ

private theorem twoB3_pair_sub {U : Set (Vec d)} {g h : Vec d → Vec d} (hg : MemVectorL2 U g)
    (hh : MemVectorL2 U h) (φ : H10Function U) :
    ∫ p in U, vecDot (g p - h p) (φ.toH1Function.grad p) =
      (∫ p in U, vecDot (g p) (φ.toH1Function.grad p)) -
        ∫ p in U, vecDot (h p) (φ.toH1Function.grad p) := by
  have h' := twoB3_pair_add (g := fun p ↦ g p - h p) (hg.sub hh) hh φ
  simp only [sub_add_cancel] at h'
  exact eq_sub_of_add_eq h'.symm

private theorem twoB3_pair_smul {U : Set (Vec d)} (r : ℝ) (g : Vec d → Vec d)
    (φ : H10Function U) :
    ∫ p in U, vecDot (r • g p) (φ.toH1Function.grad p) =
      r * ∫ p in U, vecDot (g p) (φ.toH1Function.grad p) := by
  simp only [vecDot_smul_left, integral_const_mul]

private theorem twoB3_laplacian {U : Set (Vec d)} {σ : ℝ} {u : H1Function U}
    {g : Vec d → Vec d}
    (h : IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) U u g) (φ : H10Function U) :
    σ * ∫ p in U, vecDot (u.grad p) (φ.toH1Function.grad p) =
      -∫ p in U, vecDot (g p) (φ.toH1Function.grad p) := by
  refine Eq.trans ?_ (h φ)
  simp only [Homogenization.matVecMul_scalarMatrix, vecDot_smul_left,
    integral_const_mul]

private theorem twoB3_mem_flux {x : Vec d} {l : ℤ} (ω : ℤ → ShellField d) (a b : ℤ)
    {F : Vec d → Vec d} (hF : MemVectorL2 (cube x l) F) :
    MemVectorL2 (cube x l) fun p ↦ matVecMul (shellBand ω a b p) (F p) :=
  memLp_shellBand_mulVec ω a b (compare_cube_domain x l).1.isBoundedDomain.isBounded
    (compare_cube_domain x l).1.isOpen.measurableSet hF

private theorem twoB3_mem_const (x : Vec d) (l : ℤ) (ξ : Vec d) :
    MemVectorL2 (cube x l) fun _ ↦ ξ :=
  memLp_two_const_cube x l ξ

/-- `∫ a_{l'}∇u·∇φ = ∫ a_l∇u·∇φ + ∫ (k_{l'} - k_l)∇u·∇φ`. -/
private theorem twoB3_pair_field {x : Vec d} {k : ℤ} {ν : ℝ} (hν : 0 < ν)
    (ω : ℤ → ShellField d) (l l' : ℤ) (u : H1Function (cube x k)) (φ : H10Function (cube x k)) :
    ∫ p in cube x k, vecDot (matVecMul (coeffField ν l' ω p) (u.grad p))
        (φ.toH1Function.grad p) =
      (∫ p in cube x k, vecDot (matVecMul (coeffField ν l ω p) (u.grad p))
        (φ.toH1Function.grad p)) +
      ∫ p in cube x k, vecDot (matVecMul (shellBand ω l l' p) (u.grad p))
        (φ.toH1Function.grad p) := by
  have hflux : MemVectorL2 (cube x k) fun p ↦ matVecMul (coeffField ν l ω p) (u.grad p) :=
    compare_memVectorL2_flux (coeffField_isUniformlyElliptic hν l ω
      (compare_cube_domain x k).1.isBoundedDomain.isBounded) u.grad_memVectorL2
  rw [← twoB3_pair_add hflux (twoB3_mem_flux ω l l' u.grad_memVectorL2) φ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  simp only [coeffField_eq_add_shellBand ν ω l l' p]
  exact congrArg (vecDot · _) (Matrix.add_mulVec _ _ _)

private theorem twoB3_symm [NeZero d] (ν : ℝ) (c : ℤ) (ω : ℤ → ShellField d) (U : Set (Vec d)) :
    ∀ᵐ p ∂volume.restrict U, symmPart (coeffField ν c ω p) = ν • (1 : Mat d) :=
  Filter.Eventually.of_forall (AnomalousScaling.FirstOrder.osa_symmPart_coeffField ν c ω)

/-- The hypotheses of Lemma `l.two.chain`(c) for the chain (1). -/
theorem twoRem_isChainData_one [NeZero d] {s : ℝ} (hs : 0 < s) (hs8 : s ≤ 1 / 8) {ν σc σL : ℝ}
    (hν : 0 < ν) (hσL : 0 < σL) (ω : ℤ → ShellField d)
    (hω : Cutoff.LowerTailGood ω) {c L m : ℤ} (hc : c ≤ L) (hL : L ≤ m) (x ξ : Vec d)
    (u : H1Function (cube x m))
    (hu : IsDivFormWeakSolutionOn (coeffField ν m ω) (cube x m) u 0)
    (ψ ζ : H1Function (cube x m))
    (hψ : IsDivFormWeakSolutionOn (fun _ ↦ σL • (1 : Mat d)) (cube x m) ψ
      fun p ↦ matVecMul (shellBand ω L m p) ξ)
    (hζ : IsDivFormWeakSolutionOn (fun _ ↦ σc • (1 : Mat d)) (cube x m) ζ
      fun p ↦ matVecMul (shellBand ω c L p) (ξ + ψ.grad p)) :
    IsChainData s ν σc x m (coeffField ν c ω) (twoRemAffine x m ξ) u (ψ + ζ)
      (partitionForcingBand ω c m x m u.toFun)
      fun p ↦ partitionForcingBand ω L m x m (fun q ↦ u.toFun q - vecDot ξ q) p +
        (1 - σc / σL) • partitionForcingBand ω L m x m (fun q ↦ vecDot ξ q) p +
        partitionForcingBand ω c L x m (fun q ↦ u.toFun q - vecDot ξ q - ψ.toFun q) p := by
  set ℓ := twoRemAffine x m ξ with hℓ
  have hℓf : ℓ.toFun = fun q ↦ vecDot ξ q := twoRemAffine_toFun x m ξ
  have hℓg : ℓ.grad = fun _ ↦ ξ := twoRemAffine_grad x m ξ
  set f := u - ℓ with hf
  have hff : f.toFun = fun q ↦ u.toFun q - vecDot ξ q := by
    funext q
    rw [hf, H1Function.sub_toFun, hℓf]
  have hfg : f.grad = fun q ↦ u.grad q - ξ := by
    funext q
    rw [hf, H1Function.sub_grad, hℓg]
  set h := f - ψ with hh
  have hhf : h.toFun = fun q ↦ u.toFun q - vecDot ξ q - ψ.toFun q := by
    funext q
    rw [hh, H1Function.sub_toFun, hff]
  have hhg : h.grad = fun q ↦ u.grad q - ξ - ψ.grad q := by
    funext q
    rw [hh, H1Function.sub_grad, hfg]
  have hs2 : s ≤ 1 / 2 := hs8.trans (by norm_num)
  have hG₁ := isFracField_partitionForcingBand hs hs2 ω x (l := c) (le_refl m) u
  have hA := (isFracField_partitionForcingBand hs hs2 ω x (l := L) (le_refl m) f).1
  have hB := (isFracField_partitionForcingBand hs hs2 ω x (l := L) (le_refl m) ℓ).1
  have hC := (isFracField_partitionForcingBand hs hs2 ω x (l := c) hL h).1
  rw [hff] at hA
  rw [hℓf] at hB
  rw [hhf] at hC
  have hB' : MemVectorL2 (cube x m)
      fun p ↦ (1 - σc / σL) • partitionForcingBand ω L m x m (fun q ↦ vecDot ξ q) p :=
    hB.const_smul (1 - σc / σL)
  have hAB : MemVectorL2 (cube x m)
      fun p ↦ partitionForcingBand ω L m x m (fun q ↦ u.toFun q - vecDot ξ q) p +
        (1 - σc / σL) • partitionForcingBand ω L m x m (fun q ↦ vecDot ξ q) p := hA.add hB'
  have hG₂ : MemVectorL2 (cube x m)
      fun p ↦ partitionForcingBand ω L m x m (fun q ↦ u.toFun q - vecDot ξ q) p +
        (1 - σc / σL) • partitionForcingBand ω L m x m (fun q ↦ vecDot ξ q) p +
        partitionForcingBand ω c L x m (fun q ↦ u.toFun q - vecDot ξ q - ψ.toFun q) p :=
    hAB.add hC
  refine ⟨coeffField_isUniformlyElliptic hν c ω
      (compare_cube_domain x m).1.isBoundedDomain.isBounded, twoB3_symm ν c ω _,
    ⟨ξ, Filter.Eventually.of_forall fun p ↦ congrFun hℓg p⟩, hG₁, hG₂, fun φ ↦ ?_, fun φ ↦ ?_⟩
  · have h0 := hu φ
    rw [twoB3_pair_field hν ω c m u φ] at h0
    simp only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] at h0
    rw [integral_partitionForcingBand ω hω x (hc.trans hL) le_rfl u φ]
    linarith only [h0]
  · simp only [Homogenization.matVecMul_scalarMatrix, vecDot_smul_left,
      integral_const_mul]
    have hψ' := twoB3_laplacian hψ φ
    have hζ' := twoB3_laplacian hζ φ
    have hsum : ∫ p in cube x m, vecDot ((ψ + ζ).grad p) (φ.toH1Function.grad p) =
        (∫ p in cube x m, vecDot (ψ.grad p) (φ.toH1Function.grad p)) +
          ∫ p in cube x m, vecDot (ζ.grad p) (φ.toH1Function.grad p) :=
      twoB3_pair_add ψ.grad_memVectorL2 ζ.grad_memVectorL2 φ
    have hF1 : ∫ p in cube x m, vecDot (partitionForcingBand ω c m x m u.toFun p)
          (φ.toH1Function.grad p) =
        (∫ p in cube x m, vecDot (matVecMul (shellBand ω L m p) (u.grad p))
          (φ.toH1Function.grad p)) +
        ∫ p in cube x m, vecDot (matVecMul (shellBand ω c L p) (u.grad p))
          (φ.toH1Function.grad p) := by
      rw [integral_partitionForcingBand ω hω x (hc.trans hL) le_rfl u φ,
        ← twoB3_pair_add (twoB3_mem_flux ω L m u.grad_memVectorL2)
          (twoB3_mem_flux ω c L u.grad_memVectorL2) φ]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      have hsplit : shellBand ω c m p = shellBand ω L m p + shellBand ω c L p := by
        simp only [shellBand]
        abel
      simp only [hsplit]
      exact congrArg (vecDot · _) (Matrix.add_mulVec _ _ _)
    have hPA := integral_partitionForcingBand ω hω x hL le_rfl f φ
    have hPB := integral_partitionForcingBand ω hω x hL le_rfl ℓ φ
    have hPC := integral_partitionForcingBand ω hω x hc hL h φ
    rw [hff, hfg] at hPA
    rw [hℓf, hℓg] at hPB
    rw [hhf, hhg] at hPC
    -- the three pieces of `G₂`, on the matrix side
    have hKu : ∫ p in cube x m, vecDot (matVecMul (shellBand ω L m p) (u.grad p - ξ))
          (φ.toH1Function.grad p) =
        (∫ p in cube x m, vecDot (matVecMul (shellBand ω L m p) (u.grad p))
          (φ.toH1Function.grad p)) -
        ∫ p in cube x m, vecDot (matVecMul (shellBand ω L m p) ξ) (φ.toH1Function.grad p) := by
      rw [← twoB3_pair_sub (twoB3_mem_flux ω L m u.grad_memVectorL2)
        (twoB3_mem_flux ω L m (twoB3_mem_const x m ξ)) φ]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      exact congrArg (vecDot · _) (Matrix.mulVec_sub _ _ _)
    have hKh : ∫ p in cube x m, vecDot
          (matVecMul (shellBand ω c L p) (u.grad p - ξ - ψ.grad p)) (φ.toH1Function.grad p) =
        (∫ p in cube x m, vecDot (matVecMul (shellBand ω c L p) (u.grad p))
          (φ.toH1Function.grad p)) -
        ∫ p in cube x m, vecDot (matVecMul (shellBand ω c L p) (ξ + ψ.grad p))
          (φ.toH1Function.grad p) := by
      rw [← twoB3_pair_sub (twoB3_mem_flux ω c L u.grad_memVectorL2)
        (twoB3_mem_flux ω c L (F := fun p ↦ ξ + ψ.grad p)
          ((twoB3_mem_const x m ξ).add ψ.grad_memVectorL2)) φ]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      refine congrArg (vecDot · _) ?_
      rw [sub_sub]
      exact Matrix.mulVec_sub _ _ _
    have hG2 : ∫ p in cube x m, vecDot
          (partitionForcingBand ω L m x m (fun q ↦ u.toFun q - vecDot ξ q) p +
            (1 - σc / σL) • partitionForcingBand ω L m x m (fun q ↦ vecDot ξ q) p +
            partitionForcingBand ω c L x m (fun q ↦ u.toFun q - vecDot ξ q - ψ.toFun q) p)
          (φ.toH1Function.grad p) =
        (∫ p in cube x m, vecDot
          (partitionForcingBand ω L m x m (fun q ↦ u.toFun q - vecDot ξ q) p)
          (φ.toH1Function.grad p)) +
        (1 - σc / σL) * (∫ p in cube x m, vecDot
          (partitionForcingBand ω L m x m (fun q ↦ vecDot ξ q) p) (φ.toH1Function.grad p)) +
        ∫ p in cube x m, vecDot
          (partitionForcingBand ω c L x m (fun q ↦ u.toFun q - vecDot ξ q - ψ.toFun q) p)
          (φ.toH1Function.grad p) := by
      rw [twoB3_pair_add hAB hC, twoB3_pair_add hA hB', twoB3_pair_smul]
    have hsub := twoB3_pair_sub (g := partitionForcingBand ω c m x m u.toFun) hG₁.1 hG₂ φ
    simp only [Pi.sub_apply] at hsub ⊢
    rw [hsub, hF1, hG2, hPA,
      hPB, hPC, hKu, hKh, hsum, mul_add, hζ']
    have hrψ : σc * ∫ p in cube x m, vecDot (ψ.grad p) (φ.toH1Function.grad p) =
        -(σc / σL * ∫ p in cube x m, vecDot (matVecMul (shellBand ω L m p) ξ)
          (φ.toH1Function.grad p)) := by
      rw [← mul_neg, ← hψ', ← mul_assoc, div_mul_cancel₀ _ hσL.ne']
    rw [hrψ]
    ring

/-- The hypotheses of Lemma `l.two.chain`(c) for the chain (2). -/
theorem twoRem_isChainData_two [NeZero d] {s : ℝ} (hs : 0 < s) (hs8 : s ≤ 1 / 8) {ν σc : ℝ}
    (hν : 0 < ν) (ω : ℤ → ShellField d) (hω : Cutoff.LowerTailGood ω) {c L : ℤ} (hc : c ≤ L)
    (z ξ' : Vec d) (v : H1Function (cube z L))
    (hv : IsDivFormWeakSolutionOn (coeffField ν L ω) (cube z L) v 0)
    (ζ₁ : H1Function (cube z L))
    (hζ₁ : IsDivFormWeakSolutionOn (fun _ ↦ σc • (1 : Mat d)) (cube z L) ζ₁
      fun p ↦ matVecMul (shellBand ω c L p) ξ') :
    IsChainData s ν σc z L (coeffField ν c ω) (twoRemAffine z L ξ') v ζ₁
      (partitionForcingBand ω c L z L v.toFun)
      (partitionForcingBand ω c L z L fun q ↦ v.toFun q - vecDot ξ' q) := by
  set ℓ := twoRemAffine z L ξ' with hℓ
  have hℓf : ℓ.toFun = fun q ↦ vecDot ξ' q := twoRemAffine_toFun z L ξ'
  have hℓg : ℓ.grad = fun _ ↦ ξ' := twoRemAffine_grad z L ξ'
  set f := v - ℓ with hf
  have hff : f.toFun = fun q ↦ v.toFun q - vecDot ξ' q := by
    funext q
    rw [hf, H1Function.sub_toFun, hℓf]
  have hfg : f.grad = fun q ↦ v.grad q - ξ' := by
    funext q
    rw [hf, H1Function.sub_grad, hℓg]
  have hs2 : s ≤ 1 / 2 := hs8.trans (by norm_num)
  have hG₁ := isFracField_partitionForcingBand hs hs2 ω z (l := c) (le_refl L) v
  have hG₂ := (isFracField_partitionForcingBand hs hs2 ω z (l := c) (le_refl L) f).1
  rw [hff] at hG₂
  refine ⟨coeffField_isUniformlyElliptic hν c ω
      (compare_cube_domain z L).1.isBoundedDomain.isBounded, twoB3_symm ν c ω _,
    ⟨ξ', Filter.Eventually.of_forall fun p ↦ congrFun hℓg p⟩, hG₁, hG₂, fun φ ↦ ?_, fun φ ↦ ?_⟩
  · have h0 := hv φ
    rw [twoB3_pair_field hν ω c L v φ] at h0
    simp only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] at h0
    rw [integral_partitionForcingBand ω hω z hc le_rfl v φ]
    linarith only [h0]
  · refine (hζ₁ φ).trans (congrArg Neg.neg ?_)
    have hP := integral_partitionForcingBand ω hω z hc le_rfl f φ
    rw [hff, hfg] at hP
    have hsub := twoB3_pair_sub (g := partitionForcingBand ω c L z L v.toFun) hG₁.1 hG₂ φ
    simp only [Pi.sub_apply] at hsub ⊢
    rw [hsub, hP,
      integral_partitionForcingBand ω hω z hc le_rfl v φ,
      ← twoB3_pair_sub (twoB3_mem_flux ω c L v.grad_memVectorL2)
        (twoB3_mem_flux ω c L (F := fun p ↦ v.grad p - ξ')
          (v.grad_memVectorL2.sub (twoB3_mem_const z L ξ'))) φ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    refine congrArg (vecDot · _) ?_
    have h := Matrix.mulVec_sub (shellBand ω c L p) (v.grad p) (v.grad p - ξ')
    rw [sub_sub_cancel] at h
    exact h

/-- The hypotheses of Lemma `l.two.chain`(c) for the chain (3), on `W_z = z + □_L`, for every
cube `V = y + □_j`. -/
theorem twoRem_isChainData_three [NeZero d] {s : ℝ} (hs : 0 < s) (hs8 : s ≤ 1 / 8)
    {ν σc σL : ℝ} (hν : 0 < ν) (hσL : 0 < σL) (ω : ℤ → ShellField d)
    (hω : Cutoff.LowerTailGood ω) {c L : ℤ} (m : ℤ) (hc : c ≤ L) (z ξ t : Vec d)
    (u v : H1Function (cube z L))
    (hu : IsDivFormWeakSolutionOn (coeffField ν m ω) (cube z L) u 0)
    (hv : IsDivFormWeakSolutionOn (coeffField ν L ω) (cube z L) v 0)
    (ψ ζ ζ₁ : H1Function (cube z L))
    (hψ : IsDivFormWeakSolutionOn (fun _ ↦ σL • (1 : Mat d)) (cube z L) ψ
      fun p ↦ matVecMul (shellBand ω L m p) ξ)
    (hζ : IsDivFormWeakSolutionOn (fun _ ↦ σc • (1 : Mat d)) (cube z L) ζ
      fun p ↦ matVecMul (shellBand ω c L p) (ξ + ψ.grad p))
    (hζ₁ : IsDivFormWeakSolutionOn (fun _ ↦ σc • (1 : Mat d)) (cube z L) ζ₁
      fun p ↦ matVecMul (shellBand ω c L p) (ξ + t))
    (y : Vec d) (j : ℤ) :
    let f : Vec d → ℝ := fun q ↦ u.toFun q - vecDot ξ q
    IsChainData s ν σc z L (coeffField ν c ω) (twoRemAffine z L (-t)) (u - v) (ψ + ζ - ζ₁)
      (fun p ↦ partitionForcingBand ω c L z L (fun q ↦ u.toFun q - v.toFun q) p +
        (u.toFun p - volumeAverage (cube z L) u.toFun) • bandForcing ω m L p)
      fun p ↦ partitionForcingBand ω c L z L
          (fun q ↦ f q - (v.toFun q - vecDot (ξ + t) q) - ψ.toFun q) p +
        (f p - volumeAverage (cube y j) f) • bandForcing ω m L p +
        (1 - σc / σL) •
          (vecDot ξ p - volumeAverage (cube y j) fun q ↦ vecDot ξ q) • bandForcing ω m L p := by
  intro f
  set ℓξ := twoRemAffine z L ξ with hℓξ
  have hℓf : ℓξ.toFun = fun q ↦ vecDot ξ q := twoRemAffine_toFun z L ξ
  have hℓg : ℓξ.grad = fun _ ↦ ξ := twoRemAffine_grad z L ξ
  set F := u - ℓξ with hF
  have hFf : F.toFun = f := by
    funext q
    rw [hF, H1Function.sub_toFun, hℓf]
  have hFg : F.grad = fun q ↦ u.grad q - ξ := by
    funext q
    rw [hF, H1Function.sub_grad, hℓg]
  set w := u - v with hw
  have hwf : w.toFun = fun q ↦ u.toFun q - v.toFun q := by
    funext q
    rw [hw, H1Function.sub_toFun]
  have hwg : w.grad = fun q ↦ u.grad q - v.grad q := by
    funext q
    rw [hw, H1Function.sub_grad]
  set h := F - (v - twoRemAffine z L (ξ + t)) - ψ with hh
  have hhf : h.toFun = fun q ↦ f q - (v.toFun q - vecDot (ξ + t) q) - ψ.toFun q := by
    funext q
    simp only [hh, hF, H1Function.sub_toFun, hℓf, twoRemAffine_toFun]
    rfl
  have hhg : h.grad = fun q ↦ t - ψ.grad q + (u.grad q - v.grad q) := by
    funext q
    simp only [hh, hF, H1Function.sub_grad, hℓg, twoRemAffine_grad]
    abel
  have hs2 : s ≤ 1 / 2 := hs8.trans (by norm_num)
  have hdom := (compare_cube_domain z L).1
  have hP := isFracField_partitionForcingBand hs hs2 ω z (l := c) (le_refl L) w
  rw [hwf] at hP
  have hg := isFracField_drift hs8 hs.le ω L m z L u (volumeAverage (cube z L) u.toFun)
  have hG₁ := hP.add hg
  have hA := (isFracField_partitionForcingBand hs hs2 ω z (l := c) (le_refl L) h).1
  rw [hhf] at hA
  have hB := (isFracField_drift hs8 hs.le ω L m z L F (volumeAverage (cube y j) f)).1
  rw [hFf] at hB
  have hC := (isFracField_drift hs8 hs.le ω L m z L ℓξ
    (volumeAverage (cube y j) fun q ↦ vecDot ξ q)).1
  rw [hℓf] at hC
  have hC' : MemVectorL2 (cube z L) fun p ↦ (1 - σc / σL) •
      (vecDot ξ p - volumeAverage (cube y j) fun q ↦ vecDot ξ q) • bandForcing ω m L p :=
    hC.const_smul (1 - σc / σL)
  have hAB : MemVectorL2 (cube z L)
      fun p ↦ partitionForcingBand ω c L z L
          (fun q ↦ f q - (v.toFun q - vecDot (ξ + t) q) - ψ.toFun q) p +
        (f p - volumeAverage (cube y j) f) • bandForcing ω m L p := MemLp.add hA hB
  have hG₂ : MemVectorL2 (cube z L)
      fun p ↦ partitionForcingBand ω c L z L
          (fun q ↦ f q - (v.toFun q - vecDot (ξ + t) q) - ψ.toFun q) p +
        (f p - volumeAverage (cube y j) f) • bandForcing ω m L p +
        (1 - σc / σL) •
          (vecDot ξ p - volumeAverage (cube y j) fun q ↦ vecDot ξ q) • bandForcing ω m L p :=
    MemLp.add hAB hC'
  refine ⟨coeffField_isUniformlyElliptic hν c ω hdom.isBoundedDomain.isBounded,
    twoB3_symm ν c ω _,
    ⟨-t, Filter.Eventually.of_forall fun p ↦ congrFun (twoRemAffine_grad z L (-t)) p⟩,
    hG₁, hG₂, ?_⟩
  -- the drift terms, by `(e.two.skew)`
  have hdu := integral_drift ω L m hdom u (volumeAverage (cube z L) u.toFun)
  have hdF := integral_drift ω L m hdom F (volumeAverage (cube y j) f)
  have hdℓ := integral_drift ω L m hdom ℓξ (volumeAverage (cube y j) fun q ↦ vecDot ξ q)
  rw [hFf, hFg] at hdF
  rw [hℓf, hℓg] at hdℓ
  have hKF : ∀ φ : H10Function (cube z L),
      ∫ p in cube z L, vecDot (matVecMul (shellBand ω L m p) (u.grad p - ξ))
          (φ.toH1Function.grad p) =
        (∫ p in cube z L, vecDot (matVecMul (shellBand ω L m p) (u.grad p))
          (φ.toH1Function.grad p)) -
        ∫ p in cube z L, vecDot (matVecMul (shellBand ω L m p) ξ) (φ.toH1Function.grad p) := by
    intro φ
    rw [← twoB3_pair_sub (twoB3_mem_flux ω L m u.grad_memVectorL2)
      (twoB3_mem_flux ω L m (twoB3_mem_const z L ξ)) φ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    exact congrArg (vecDot · _) (Matrix.mulVec_sub _ _ _)
  have hG1 : ∀ φ : H10Function (cube z L),
      ∫ p in cube z L, vecDot
          (partitionForcingBand ω c L z L (fun q ↦ u.toFun q - v.toFun q) p +
            (u.toFun p - volumeAverage (cube z L) u.toFun) • bandForcing ω m L p)
          (φ.toH1Function.grad p) =
        (∫ p in cube z L, vecDot (matVecMul (shellBand ω c L p) (w.grad p))
          (φ.toH1Function.grad p)) +
        ∫ p in cube z L, vecDot (matVecMul (shellBand ω L m p) (u.grad p))
          (φ.toH1Function.grad p) := by
    intro φ
    have hPw := integral_partitionForcingBand ω hω z hc le_rfl w φ
    rw [hwf] at hPw
    rw [twoB3_pair_add hP.1 hg.1, hPw, hdu]
  refine ⟨fun φ ↦ ?_, fun φ ↦ ?_⟩
  · rw [hG1]
    have hu0 := hu φ
    have hv0 := hv φ
    rw [twoB3_pair_field hν ω L m u φ] at hu0
    simp only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] at hu0 hv0
    have hsplit := twoB3_pair_field hν ω c L w φ
    have hsub : ∫ p in cube z L, vecDot (matVecMul (coeffField ν L ω p) (w.grad p))
          (φ.toH1Function.grad p) =
        (∫ p in cube z L, vecDot (matVecMul (coeffField ν L ω p) (u.grad p))
          (φ.toH1Function.grad p)) -
        ∫ p in cube z L, vecDot (matVecMul (coeffField ν L ω p) (v.grad p))
          (φ.toH1Function.grad p) := by
      have hell := coeffField_isUniformlyElliptic hν L ω hdom.isBoundedDomain.isBounded
      rw [← twoB3_pair_sub (compare_memVectorL2_flux hell u.grad_memVectorL2)
        (compare_memVectorL2_flux hell v.grad_memVectorL2) φ]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      simp only [hwg]
      exact congrArg (vecDot · _) (Matrix.mulVec_sub _ _ _)
    linarith only [hu0, hv0, hsplit, hsub]
  · simp only [Homogenization.matVecMul_scalarMatrix, vecDot_smul_left,
      integral_const_mul]
    have hψ' := twoB3_laplacian hψ φ
    have hζ' := twoB3_laplacian hζ φ
    have hζ₁' := twoB3_laplacian hζ₁ φ
    have hsum : ∫ p in cube z L, vecDot ((ψ + ζ - ζ₁).grad p) (φ.toH1Function.grad p) =
        (∫ p in cube z L, vecDot (ψ.grad p) (φ.toH1Function.grad p)) +
          (∫ p in cube z L, vecDot (ζ.grad p) (φ.toH1Function.grad p)) -
          ∫ p in cube z L, vecDot (ζ₁.grad p) (φ.toH1Function.grad p) := by
      rw [← twoB3_pair_add ψ.grad_memVectorL2 ζ.grad_memVectorL2 φ,
        ← twoB3_pair_sub (g := fun p ↦ ψ.grad p + ζ.grad p)
          (ψ.grad_memVectorL2.add ζ.grad_memVectorL2) ζ₁.grad_memVectorL2 φ]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      simp only [H1Function.sub_grad, H1Function.add_grad]
    have hKh : ∫ p in cube z L, vecDot (matVecMul (shellBand ω c L p) (h.grad p))
          (φ.toH1Function.grad p) =
        (∫ p in cube z L, vecDot (matVecMul (shellBand ω c L p) (ξ + t))
          (φ.toH1Function.grad p)) -
        (∫ p in cube z L, vecDot (matVecMul (shellBand ω c L p) (ξ + ψ.grad p))
          (φ.toH1Function.grad p)) +
        ∫ p in cube z L, vecDot (matVecMul (shellBand ω c L p) (w.grad p))
          (φ.toH1Function.grad p) := by
      have h1 := twoB3_mem_flux ω c L (twoB3_mem_const z L (ξ + t))
      have h2 := twoB3_mem_flux ω c L (F := fun p ↦ ξ + ψ.grad p)
        ((twoB3_mem_const z L ξ).add ψ.grad_memVectorL2)
      have h3 := twoB3_mem_flux ω c L w.grad_memVectorL2
      have h12 : MemVectorL2 (cube z L) fun p ↦ matVecMul (shellBand ω c L p) (ξ + t) -
          matVecMul (shellBand ω c L p) (ξ + ψ.grad p) := MemLp.sub h1 h2
      rw [← twoB3_pair_sub h1 h2 φ, ← twoB3_pair_add h12 h3 φ]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      refine congrArg (vecDot · _) ?_
      have hv : h.grad p = (ξ + t) - (ξ + ψ.grad p) + w.grad p := by
        rw [hhg, hwg, add_sub_add_left_eq_sub]
      simp only [hv]
      exact (Matrix.mulVec_add _ _ _).trans (congrArg (· + _) (Matrix.mulVec_sub _ _ _))
    have hG2 : ∫ p in cube z L, vecDot
          (partitionForcingBand ω c L z L
              (fun q ↦ f q - (v.toFun q - vecDot (ξ + t) q) - ψ.toFun q) p +
            (f p - volumeAverage (cube y j) f) • bandForcing ω m L p +
            (1 - σc / σL) •
              (vecDot ξ p - volumeAverage (cube y j) fun q ↦ vecDot ξ q) • bandForcing ω m L p)
          (φ.toH1Function.grad p) =
        (∫ p in cube z L, vecDot (matVecMul (shellBand ω c L p) (h.grad p))
          (φ.toH1Function.grad p)) +
        ((∫ p in cube z L, vecDot (matVecMul (shellBand ω L m p) (u.grad p))
            (φ.toH1Function.grad p)) -
          ∫ p in cube z L, vecDot (matVecMul (shellBand ω L m p) ξ) (φ.toH1Function.grad p)) +
        (1 - σc / σL) *
          ∫ p in cube z L, vecDot (matVecMul (shellBand ω L m p) ξ) (φ.toH1Function.grad p) := by
      have hPh := integral_partitionForcingBand ω hω z hc le_rfl h φ
      rw [hhf] at hPh
      rw [twoB3_pair_add hAB hC', twoB3_pair_add hA hB, twoB3_pair_smul, hPh, hdF, hdℓ, hKF]
    have hsub := twoB3_pair_sub (g := fun p ↦ partitionForcingBand ω c L z L
        (fun q ↦ u.toFun q - v.toFun q) p +
          (u.toFun p - volumeAverage (cube z L) u.toFun) • bandForcing ω m L p) hG₁.1 hG₂ φ
    simp only [Pi.sub_apply] at hsub ⊢
    rw [hsub, hG1, hG2, hKh, hsum, mul_sub, mul_add, hζ', hζ₁']
    have hrψ : σc * ∫ p in cube z L, vecDot (ψ.grad p) (φ.toH1Function.grad p) =
        -(σc / σL * ∫ p in cube z L, vecDot (matVecMul (shellBand ω L m p) ξ)
          (φ.toH1Function.grad p)) := by
      rw [← mul_neg, ← hψ', ← mul_assoc, div_mul_cancel₀ _ hσL.ne']
    rw [hrψ]
    ring

end AnomalousScaling.TwoLevel
