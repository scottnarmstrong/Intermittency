module

public import SpontaneousStochasticity.Viscous.Tests.Cube
import SpontaneousStochasticity.Viscous.Assembly.CubeLoad
import SpontaneousStochasticity.Viscous.Assembly.CubeMeasurable

/-! # Joint measurability of iterated killed resolvent representatives -/

public section

namespace SpontaneousStochasticity.Viscous

open Homogenization MarkovProcess.Semigroup MeasureTheory Set
open scoped BoundedContinuousFunction

noncomputable section

variable {d : ℕ} [NeZero d] {gamma : ℝ} (hd : 2 ≤ d)
  (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)

private theorem measurable_viscousCubeIterateToL2 (z : Vec d) {r : ℝ} (hr : 0 < r)
    [CompactSpace (closure (openCube z r))]
    (data : List (PositiveShift × (openCube z r →ᵇ ℝ))) :
    @Measurable _ _ inferInstance (borel (ScalarL2 (openCube z r)))
      (fun p : OmegaReg d gamma × {v : ℝ // 0 < v} =>
        viscousCubeRepToL2 (viscousCube_domain z r)
          ((viscousCubeIterate hd hgamma p.1 p.2 z hr data).restrict (closure (openCube z r)))) := by
  let Q := openCube z r
  let hQ := viscousCube_domain z r
  let : MeasurableSpace (ScalarL2 Q) := borel (ScalarL2 Q)
  have : BorelSpace (ScalarL2 Q) := ⟨rfl⟩
  induction data with
  | nil =>
    simpa only [viscousCubeIterate] using measurable_const
  | cons head rest ih =>
    obtain ⟨lam, f⟩ := head
    let V (p : OmegaReg d gamma × {v : ℝ // 0 < v}) :=
      viscousCubeIterate hd hgamma p.1 p.2 z hr rest
    let g (p : OmegaReg d gamma × {v : ℝ // 0 < v}) : Q →ᵇ ℝ :=
      f * restrictCubeContinuous z r (V p)
    let F (p : OmegaReg d gamma × {v : ℝ // 0 < v}) :=
      viscousCubeLoadMul z r f (viscousCubeRepToL2 hQ ((V p).restrict (closure Q)))
    have hF : Measurable F := (viscousCubeLoadMul z r f).continuous.measurable.comp ih
    have hFG (p : OmegaReg d gamma × {v : ℝ // 0 < v}) :
        F p =ᵐ[volumeMeasureOn Q] extendCubeDatum Q (g p) := by
      filter_upwards [viscousCubeLoadMul_ae z r f (viscousCubeRepToL2 hQ ((V p).restrict (closure Q))),
        viscousCubeRepToL2_ae hQ ((V p).restrict (closure Q)),
        ae_restrict_mem (μ := volume) hQ.isOpen.measurableSet] with x hmul hval hx
      rw [hmul, hval hx, extendCubeDatum_apply, extendCubeDatum_apply,
        dite_eq_left hx, dite_eq_left hx]
      rfl
    simpa only [viscousCubeIterate] using
      measurable_viscousCubeRepToL2_of_load hd hgamma z hr lam.property.le
        measurable_fst measurable_snd F hF (fun p => extendCubeDatum Q (g p))
        (fun p => measurable_extendCubeDatum z r (g p)) (fun p => ‖g p‖)
        (fun p => abs_extendCubeDatum_le_norm z r (g p)) hFG

/-- At every sample, viscosity and starting point, the canonical cube
iterate is jointly measurable. -/
theorem measurable_viscousCubeIterate_joint (z : Vec d) {r : ℝ} (hr : 0 < r)
    (data : List (PositiveShift × (openCube z r →ᵇ ℝ))) :
    Measurable (fun p : (OmegaReg d gamma × {v : ℝ // 0 < v}) × Vec d =>
      viscousCubeIterate hd hgamma p.1.1 p.1.2 z hr data p.2) := by
  let Q := openCube z r
  let hQ := viscousCube_domain z r
  let : CompactSpace (closure Q) :=
    isCompact_iff_compactSpace.mp hQ.isBoundedDomain.isBounded.isCompact_closure
  cases data with
  | nil =>
    simpa only [viscousCubeIterate, ContinuousMap.const_apply] using measurable_const
  | cons head rest =>
    let V (p : OmegaReg d gamma × {v : ℝ // 0 < v}) :=
      viscousCubeIterate hd hgamma p.1 p.2 z hr (head :: rest)
    have h := measurable_viscousCubeRep_eval hQ
      (v := fun p => (V p).restrict (closure Q))
      (measurable_viscousCubeIterateToL2 hd hgamma z hr (head :: rest))
    convert h using 1
    funext p
    unfold viscousCubeRepExtend
    by_cases hx : p.2 ∈ Q
    · rw [dite_eq_left hx]
      rfl
    · rw [dite_eq_right hx]
      obtain ⟨lam, f⟩ := head
      let g := f * restrictCubeContinuous z r
        (viscousCubeIterate hd hgamma p.1.1 p.1.2 z hr rest)
      exact ((viscousCubeRep_spec hgamma p.1.1 p.1.2 hd z hr lam lam.property.le
        (extendCubeDatum Q g) (measurable_extendCubeDatum z r g)
        (abs_extendCubeDatum_le_norm z r g)).1 p.2 hx)

/-- Specialization of joint measurability to a fixed viscosity. -/
theorem measurable_viscousCubeIterate (nu : {v : ℝ // 0 < v})
    (z : Vec d) {r : ℝ} (hr : 0 < r)
    (data : List (PositiveShift × (openCube z r →ᵇ ℝ))) :
    Measurable (fun p : OmegaReg d gamma × Vec d =>
      viscousCubeIterate hd hgamma p.1 nu z hr data p.2) :=
  (measurable_viscousCubeIterate_joint hd hgamma z hr data).comp
    ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)

end

end SpontaneousStochasticity.Viscous
