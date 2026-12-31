module

public import SpontaneousStochasticity.Viscous.Assembly.CubeCovariance
public import SpontaneousStochasticity.Viscous.Tests.Cube

/-! # Affine covariance of the viscous cube iterates -/

public section

namespace SpontaneousStochasticity.Viscous

open Homogenization MarkovProcess.Semigroup MeasureTheory Set
open scoped BoundedContinuousFunction

noncomputable section

variable {d : ℕ}

private theorem extendCubeDatum_mul_restrictCube (z : Vec d) (r : ℝ)
    (f : openCube z r →ᵇ ℝ) (V : C(Vec d, ℝ)) (x : Vec d) :
    extendCubeDatum (openCube z r) (f * restrictCubeContinuous z r V) x =
      extendCubeDatum (openCube z r) f x * V x := by
  rw [extendCubeDatum_apply, extendCubeDatum_apply]
  by_cases hx : x ∈ openCube z r
  · rw [dite_eq_left hx, dite_eq_left hx]
    rfl
  · rw [dite_eq_right hx, dite_eq_right hx, zero_mul]

variable [NeZero d]

/-- Every step of the cube iterate contributes one clock factor under triadic
dilation, as in sections/07-exits.tex:40. -/
theorem viscousCubeIterate_triadic (hd : 2 ≤ d) {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : {v : ℝ // 0 < v}) (z : Vec d) (l : ℤ) (c : Vec d) {r : ℝ} (hr : 0 < r)
    (data : List (PositiveShift × (openCube c r →ᵇ ℝ))) :
    let s : ℝ := (3 : ℝ) ^ l
    let b : ℝ := (3 : ℝ) ^ (-gamma * (l : ℝ))
    let t : ℝ := (3 : ℝ) ^ ((2 - gamma) * (l : ℝ))
    let j' := Gauge.dilateOmegaReg l (Gauge.translateOmegaReg z j)
    let c' := s⁻¹ • (c - z)
    let r' := r / s
    let hs := zpow_pos (by norm_num : (0 : ℝ) < 3) l
    let hr' := div_pos hr hs
    let ht := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) ((2 - gamma) * (l : ℝ))
    let nu' : {v : ℝ // 0 < v} := ⟨b * nu.1,
      mul_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _) nu.2⟩
    let transfer (a : PositiveShift × (openCube c r →ᵇ ℝ)) :
        PositiveShift × (openCube c' r' →ᵇ ℝ) :=
      (⟨t * a.1.1, mul_pos ht a.1.2⟩, viscousAffineCubeBCF z c r hs a.2)
    ∀ y, viscousCubeIterate hd hgamma j nu c hr data (z + s • y) =
      t ^ data.length * viscousCubeIterate hd hgamma j' nu' c' hr' (data.map transfer) y := by
  intro s b t j' c' r' hs hr' ht nu' transfer
  induction data with
  | nil =>
    intro y
    simp only [viscousCubeIterate, List.length_nil, List.map_nil,
      pow_zero, one_mul, ContinuousMap.const_apply]
  | cons head tail ih =>
    obtain ⟨lam, f⟩ := head
    intro y
    let V := viscousCubeIterate hd hgamma j nu c hr tail
    let W := viscousCubeIterate hd hgamma j' nu' c' hr' (tail.map transfer)
    let f' := viscousAffineCubeBCF z c r hs f
    let g := f * restrictCubeContinuous c r V
    let g' := f' * restrictCubeContinuous c' r' W
    let F := extendCubeDatum (openCube c r) g
    let G := extendCubeDatum (openCube c' r') g'
    let hF := measurable_extendCubeDatum c r g
    let hG := measurable_extendCubeDatum c' r' g'
    let hFD := abs_extendCubeDatum_le_norm c r g
    let hGE := abs_extendCubeDatum_le_norm c' r' g'
    let hF' : Measurable (fun x => F (z + s • x)) :=
      hF.comp (continuous_const.add (continuous_const_smul s)).measurable
    have hFG : (fun x => F (z + s • x)) =ᵐ[volumeMeasureOn (openCube c' r')]
        fun x => t ^ tail.length * G x := by
      exact Filter.Eventually.of_forall fun x => by
        change extendCubeDatum (openCube c r) (f * restrictCubeContinuous c r V) (z + s • x) =
          t ^ tail.length * extendCubeDatum (openCube c' r') (f' * restrictCubeContinuous c' r' W) x
        have hVW : V (z + s • x) = t ^ tail.length * W x := ih x
        rw [extendCubeDatum_mul_restrictCube, extendCubeDatum_mul_restrictCube,
          ← viscousAffineCubeBCF_extend z c r hs f, hVW]
        ring
    have hscale := viscousCubeRep_smul_ae hd hgamma j' nu' c' hr'
      (mul_nonneg ht.le lam.2.le) (t ^ tail.length) (fun x => F (z + s • x)) G hF' hG
      (fun x => hFD (z + s • x)) hGE hFG
    change viscousCubeRep hgamma j nu hd c hr lam lam.2.le F hF hFD (z + s • y) =
      t ^ (tail.length + 1) * viscousCubeRep hgamma j' nu' hd c' hr' (t * lam.1)
        (mul_nonneg ht.le lam.2.le) G hG hGE y
    rw [viscousCubeRep_triadic hd hgamma j nu z l c hr lam.2.le F hF hFD y]
    change t * viscousCubeRep hgamma j' nu' hd c' hr' (t * lam.1)
        (mul_nonneg ht.le lam.2.le) (fun x => F (z + s • x)) hF'
          (fun x => hFD (z + s • x)) y = _
    rw [hscale]
    simp only [ContinuousMap.smul_apply, smul_eq_mul, pow_succ', mul_assoc]
    rfl

end

end SpontaneousStochasticity.Viscous
