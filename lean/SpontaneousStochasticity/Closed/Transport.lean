module

public import SpontaneousStochasticity.Resolvent.Killed.SampleMeasurability
public import SpontaneousStochasticity.Scale.Iterated
public import SpontaneousStochasticity.Shell.Actions
import SpontaneousStochasticity.Resolvent.Killed.Stream

/-!
# Transport to the side-three cube

The affine pullback at scale M - 1 sends the cube of side 3^M to the
centered cube of side three. The translated and dilated sample has the same
law as the original sample.
-/

public section

namespace SpontaneousStochasticity.Closed

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Resolvent Scale Set
open scoped ENNReal

/-- The pullback cube at the scale M - 1 is the centered side-three cube. -/
theorem closedCube_pullback_eq_unit {d : ℕ} (z : Vec d) (M : ℤ) :
    openCube (((3 : ℝ) ^ (M - 1))⁻¹ • (z - z))
      ((3 : ℝ) ^ M / (3 : ℝ) ^ (M - 1)) = openCube (0 : Vec d) 3 := by
  rw [sub_self, smul_zero, ← zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0),
    show M - (M - 1) = 1 by omega, zpow_one]

/-- Every closed-cube point is the image of a point in the affine pullback cube. -/
theorem closedCube_affine_surjective {d : ℕ} (z c : Vec d) (r : ℝ)
    {s : ℝ} (hs : 0 < s) : Function.Surjective (affineClosedCubeMap z c r hs) := by
  let Q' := openCube (s⁻¹ • (c - z)) (r / s)
  let A (y : Vec d) := z + s • y
  have hc : Continuous A := continuous_const.add (continuous_const_smul s)
  have hcpt : IsCompact (closure Q') :=
    (killed_openCube_domain (s⁻¹ • (c - z)) (r / s)).isBoundedDomain.isBounded.isCompact_closure
  have hImage : A '' closure Q' = closure (openCube c r) :=
    (image_closure_of_isCompact hcpt hc.continuousOn).trans
      (congrArg closure (affine_image_openCube z c r hs))
  intro x
  have hx : (x : Vec d) ∈ A '' closure Q' := hImage.symm ▸ x.property
  obtain ⟨y, hy, he⟩ := hx
  exact ⟨⟨y, hy⟩, Subtype.ext he⟩

/-- The affine pullback of a load is bounded by the original essential supremum. -/
theorem closedCube_pullback_eLpNorm_top_le {d : ℕ} (z c : Vec d) (r : ℝ)
    {s : ℝ} (hs : 0 < s) (f : KilledBoundedLoad (openCube c r)) :
    let Q' := openCube (s⁻¹ • (c - z)) (r / s)
    eLpNorm (affineCubePullbackLoad z c r hs f).1 ∞ (volume.restrict Q') ≤
      eLpNorm f.1 ∞ (volume.restrict (openCube c r)) := by
  intro Q'
  let g := affineCubePullbackLoad z c r hs f
  change eLpNorm g.1 ∞ _ ≤ eLpNorm f.1 ∞ _
  rw [eLpNorm_exponent_top g.2.aestronglyMeasurable, eLpNorm_exponent_top f.2.aestronglyMeasurable]
  apply eLpNormEssSup_le_of_ae_enorm_bound
  filter_upwards [affineCubePullbackLoad_ae z c r hs f,
    (quasiMeasurePreserving_affine_openCube z c r hs).ae
      (ae_le_eLpNormEssSup (f := f.1) (μ := volume.restrict (openCube c r)))] with x hx h
  exact hx.symm ▸ h

/-- The environment transported from a translated cube of side 3^M has
the original shell law. -/
theorem closedCube_transport_measurePreserving {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    (z : Vec d) (M : ℤ) :
    MeasurePreserving (Shell.dilate gamma (M - 1) ∘ ShellField.translateSequence z)
      P.toMeasure P.toMeasure :=
  (Shell.measurePreserving_dilate hP (M - 1)).comp (Shell.measurePreserving_translate hP z)

/-- The closed-cube transport identity at the scale M - 1, in the affine
pullback carrier identified by closedCube_pullback_eq_unit. -/
theorem closedCube_transport {d : ℕ} [NeZero d] {gamma : ℝ} (hd : 2 ≤ d)
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (adjoint : Bool) (z : Vec d) (M : ℤ) (nu lam : Ioi (0 : ℝ)) :
    let s := (3 : ℝ) ^ (M - 1)
    let r := (3 : ℝ) ^ M
    let l := M - 1
    let b := (3 : ℝ) ^ (-gamma * (l : ℝ))
    let t := (3 : ℝ) ^ ((2 - gamma) * (l : ℝ))
    let jSign := if adjoint then killedNegateSample j else j
    let j' := Gauge.dilateOmegaReg l (Gauge.translateOmegaReg z jSign)
    let hs : 0 < s := zpow_pos zero_lt_three _
    let hr : 0 < r := zpow_pos zero_lt_three _
    let ht : 0 < t := Real.rpow_pos_of_pos zero_lt_three _
    let nu' : Ioi (0 : ℝ) := ⟨b * nu, mul_pos (Real.rpow_pos_of_pos zero_lt_three _) nu.property⟩
    let discount (a : Ioi (0 : ℝ)) : Ioi (0 : ℝ) := ⟨t * a, mul_pos ht a.property⟩
    let data := affineCubePullbackLoad z z r hs
    ∀ (f : KilledBoundedLoad (openCube z r))
      (tail : List (Ioi (0 : ℝ) × KilledBoundedLoad (openCube z r)))
      (y : closure (openCube (s⁻¹ • (z - z)) (r / s))),
      killedIteratedResolventRep hd hg jSign z hr nu lam f tail (affineClosedCubeMap z z r hs y) =
        (3 : ℝ) ^ ((2 - gamma) * (l : ℝ) * ((tail.length + 1 : ℕ) : ℝ)) *
          killedIteratedResolventRep hd hg j' (s⁻¹ • (z - z)) (div_pos hr hs) nu'
            (discount lam) (data f) (tail.map fun p => (discount p.1, data p.2)) y := by
  intro s r l b t jSign j' hs hr ht nu' discount data f tail y
  exact killedIteratedResolventRep_triadic hd hg jSign z l z hr nu lam f tail y

end SpontaneousStochasticity.Closed
