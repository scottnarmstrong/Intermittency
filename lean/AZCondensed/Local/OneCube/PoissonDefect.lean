module

public import AZCondensed.Frozen.Defs.IsUniformlyElliptic
public import Algsuperdiff.Section4.Support.Dirichlet
import AZCondensed.Prelim.DirichletMap.Boundary
import Homogenization.PDE.DirichletRHS
import Homogenization.Sobolev.Foundations.CoerciveH1
import Homogenization.Ambient.BlockMatrix

/-! # The Poisson equation for the difference between two replacements -/

public section

open MeasureTheory Homogenization Algsuperdiff.Section4.Support AZCondensed.DirichletMap

namespace AZCondensed.Local.OneCube

/-- Subtracting the two weak equations gives the zero-trace Poisson equation
with the flux defect and the forcing difference. The sign of the correction
corresponds to `Δ p = div F`. -/
theorem exists_poisson_replacement_defect {d : ℕ} {Q : Set (Vec d)}
    {a : CoeffField d} (ha : IsUniformlyElliptic Q a) {σ : ℝ} (hσ : 0 < σ)
    (u v : H1Function Q) (g g' : Vec d → Vec d)
    (hg : MemVectorL2 Q g) (hg' : MemVectorL2 Q g')
    (hu : IsDivFormWeakSolutionOn a Q u g)
    (hv : IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) Q v g')
    (ht : HasZeroTraceDifferenceOn Q u v) :
    let F := fun x ↦ σ⁻¹ • (matVecMul (a x - σ • (1 : Mat d)) (u.grad x) + (g x - g' x))
    MemVectorL2 Q F ∧
    ∃ p : H10Function Q,
      (∀ x, p.toH1Function.toFun x = v x - u x) ∧
      (∀ x, p.toH1Function.grad x = v.grad x - u.grad x) ∧
      ∀ φ : H10Function Q,
        (∫ x in Q, vecDot (p.toH1Function.grad x) (φ.toH1Function.grad x)) =
          ∫ x in Q, vecDot (F x) (φ.toH1Function.grad x) := by
  intro F
  have haL := memVectorL2_coeff_mul ha u.grad_memVectorL2
  have hσL : MemVectorL2 Q (fun x ↦ σ • u.grad x) := u.grad_memVectorL2.const_smul σ
  have hF (x : Vec d) : F x =
      σ⁻¹ • (matVecMul (a x) (u.grad x) - σ • u.grad x + (g x - g' x)) := by
    change σ⁻¹ • (_ + _) = _
    rw [sub_matVecMul, smul_matVecMul,
      show matVecMul (1 : Mat d) (u.grad x) = u.grad x from Matrix.one_mulVec _]
  refine ⟨?_, ?_⟩
  · rw [show F = _ from funext hF]
    exact ((haL.sub hσL).add (hg.sub hg')).const_smul (σ⁻¹ : ℝ)
  obtain ⟨p, hpf, hpg⟩ := ht
  have hpf' (x : Vec d) : (-p).toH1Function.toFun x = v x - u x := by
    change ((-1 : ℝ) • p.toH1Function).toFun x = _
    rw [H1Function.smul_toFun]
    change (-1 : ℝ) * p.toH1Function.toFun x = _
    rw [hpf x]
    ring
  have hpg' (x : Vec d) : (-p).toH1Function.grad x = v.grad x - u.grad x := by
    change ((-1 : ℝ) • p.toH1Function).grad x = _
    rw [H1Function.smul_grad]
    change (-1 : ℝ) • p.grad x = _
    rw [neg_one_smul, hpg x]
    abel
  refine ⟨-p, hpf', hpg', fun φ ↦ ?_⟩
  have hφ := φ.toH1Function.grad_memVectorL2
  have hmatrix (x : Vec d) : matVecMul (σ • (1 : Mat d)) (v.grad x) = σ • v.grad x := by
    rw [smul_matVecMul,
      show matVecMul (1 : Mat d) (v.grad x) = v.grad x from Matrix.one_mulVec _]
  have hev := hv φ
  change (∫ x in Q, vecDot (matVecMul (σ • (1 : Mat d)) (v.grad x))
    (φ.toH1Function.grad x)) = _ at hev
  simp_rw [hmatrix, vecDot_smul_left] at hev
  rw [integral_const_mul] at hev
  have dot_sub (a b c : Vec d) : vecDot (a - b) c = vecDot a c - vecDot b c := by
    rw [sub_eq_add_neg a b, vecDot_add_left, vecDot_neg_left, sub_eq_add_neg]
  simp_rw [hpg', hF, vecDot_smul_left, vecDot_add_left, dot_sub]
  have hFa : IntegrableOn (fun x ↦ vecDot (matVecMul (a x) (u.grad x)) (φ.grad x)) Q :=
    integrableOn_vecDot_of_memVectorL2 haL hφ
  have hFu : IntegrableOn (fun x ↦ vecDot (σ • u.grad x) (φ.grad x)) Q :=
    integrableOn_vecDot_of_memVectorL2 hσL hφ
  have hFg : IntegrableOn (fun x ↦ vecDot (g x) (φ.grad x)) Q :=
    integrableOn_vecDot_of_memVectorL2 hg hφ
  have hFg' : IntegrableOn (fun x ↦ vecDot (g' x) (φ.grad x)) Q :=
    integrableOn_vecDot_of_memVectorL2 hg' hφ
  have hFa' : IntegrableOn (fun x ↦ vecDot (matVecMul (a x) (u.grad x)) (φ.grad x) -
      vecDot (σ • u.grad x) (φ.grad x)) Q := hFa.sub hFu
  have hFd' : IntegrableOn (fun x ↦ vecDot (g x) (φ.grad x) - vecDot (g' x) (φ.grad x)) Q :=
    hFg.sub hFg'
  rw [integral_const_mul, integral_add hFa' hFd', integral_sub hFa hFu, integral_sub hFg hFg',
    integral_sub (integrableOn_vecDot_of_memVectorL2 v.grad_memVectorL2 hφ)
      (integrableOn_vecDot_of_memVectorL2 u.grad_memVectorL2 hφ), hu φ]
  simp_rw [vecDot_smul_left, integral_const_mul]
  field_simp [hσ.ne']
  linarith only [hev]

end AZCondensed.Local.OneCube
