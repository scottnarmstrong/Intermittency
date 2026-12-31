module

public import SpontaneousStochasticity.Frozen.Defs.OpenCube
public import Homogenization.CoarseGraining.Definitions
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # The flux decomposition on the smaller omission boxes -/

public section

namespace SpontaneousStochasticity.Omit

open Homogenization MeasureTheory

private theorem averageFlux_add_constantMatrix {d : ℕ} (Q : Set (Vec d))
    (f g : Vec d → Vec d) (K : Mat d)
    (hf : ∀ i, IntegrableOn (fun y => f y i) Q)
    (hg : ∀ i, IntegrableOn (fun y => g y i) Q) :
    volumeAverageVec Q (fun y => f y + matVecMul K (g y)) =
      volumeAverageVec Q f + matVecMul K (volumeAverageVec Q g) := by
  funext i
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin d)),
      Integrable (fun y => K i j * g y j) (volume.restrict Q) :=
    fun j _ => (hg j).const_mul _
  have hadd := integral_add (hf i) (integrable_finsetSum Finset.univ hint)
  have hsum := integral_finsetSum Finset.univ hint
  change (volume Q).toReal⁻¹ *
      (∫ y in Q, f y i + ∑ j, K i j * g y j) =
    (volume Q).toReal⁻¹ * (∫ y in Q, f y i) +
      ∑ j, K i j * ((volume Q).toReal⁻¹ * (∫ y in Q, g y j))
  rw [hadd, hsum, mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul, mul_left_comm]

private theorem boxFlux_decompose {d : ℕ} (σ : ℝ) (B Btr : Mat d)
    (f p q : Vec d) :
    f + matVecMul (σ • B) p - matVecMul (σ • ((1 : Mat d) + Btr)) q =
      (f - σ • p) + matVecMul (σ • (B - Btr)) p +
        matVecMul (σ • ((1 : Mat d) + Btr)) (p - q) := by
  have hId : matVecMul (1 : Mat d) p = p := by
    funext i
    simp [matVecMul, Matrix.one_apply]
  let M := σ • ((1 : Mat d) + Btr)
  have hd : matVecMul M (p - q) = matVecMul M p - matVecMul M q := by
    simp only [sub_eq_add_neg, matVecMul_add, matVecMul_neg]
  have hb : matVecMul (σ • (B - Btr)) p = σ • matVecMul B p - σ • matVecMul Btr p := by
    rw [smul_matVecMul, sub_matVecMul, smul_sub]
  have hc : matVecMul M p = σ • p + σ • matVecMul Btr p := by
    dsimp only [M]
    rw [smul_matVecMul, add_matVecMul, hId, smul_add]
  change _ - matVecMul M q = _ + _ + matVecMul M (p - q)
  rw [hd, hb, hc, smul_matVecMul]
  abel

/-- The box flux identity of `sections/05-contraction.tex:199–204`.
The centered coefficient subtracts the value of the upper skew at the box
center. The comparison flux uses the clipped skew at that same center. -/
theorem omission_box_flux_identity {d : ℕ} (A B Btr : Vec d → Mat d)
    (g : Vec d → Vec d) (v x : Vec d) (σ : ℝ) (n₁ : ℤ)
    (hg : ∀ i, IntegrableOn (fun y => g y i) (openCube x ((3 : ℝ) ^ n₁)))
    (hf : ∀ i, IntegrableOn
      (fun y => matVecMul (A y + σ • (B y - B x)) (g y) i)
      (openCube x ((3 : ℝ) ^ n₁))) :
    let Q := openCube x ((3 : ℝ) ^ n₁)
    let p := volumeAverageVec Q g
    let r := volumeAverageVec Q (fun y => matVecMul (A y + σ • (B y - B x)) (g y)) - σ • p
    volumeAverageVec Q (fun y => matVecMul (A y + σ • B y) (g y)) -
      matVecMul (σ • ((1 : Mat d) + Btr x)) v =
        r + matVecMul (σ • (B x - Btr x)) p +
          matVecMul (σ • ((1 : Mat d) + Btr x)) (p - v) := by
  intro Q p r
  let f := fun y => matVecMul (A y + σ • (B y - B x)) (g y)
  have heq : (fun y => matVecMul (A y + σ • B y) (g y)) =
      fun y => f y + matVecMul (σ • B x) (g y) := by
    funext y
    have ha : A y + σ • B y = A y + σ • (B y - B x) + σ • B x := by
      rw [smul_sub]
      abel
    rw [ha, add_matVecMul]
  rw [heq, averageFlux_add_constantMatrix Q f g (σ • B x) hf hg]
  exact boxFlux_decompose σ (B x) (Btr x) (volumeAverageVec Q f) p v

end SpontaneousStochasticity.Omit
