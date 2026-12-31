module

public import SpontaneousStochasticity.Interfaces.Oplimit
import SpontaneousStochasticity.CurrentOperatorLimit.DirichletSobolev
import SpontaneousStochasticity.CurrentOperatorLimit.ViscousFlux
import SpontaneousStochasticity.Cellpair.NegativeGradient
import SpontaneousStochasticity.Cellpair.Projection
import SpontaneousStochasticity.Cellprob.CurrentEstimate
import SpontaneousStochasticity.Resolvent.Energy
import SpontaneousStochasticity.Resolvent.Killed.Stream

/-! # The cell estimate for the zero extension of each signed viscous resolvent -/

public section

namespace SpontaneousStochasticity.CurrentOperatorLimit

open Cellpair Cellprob Homogenization Homogenization.Book.Ch02 MeasureTheory Resolvent TopologicalSpace
open Algsuperdiff.Section4.Provider.ExcessDecay
open DivergenceFormProcess.Form ZeroTraceSobolev
open scoped ENNReal RealInnerProductSpace

private theorem oplimit_weak_smoothing_arithmetic (K B N E G : ℝ)
    (hK : 1 ≤ K) (hB : 0 ≤ B) (hN : 0 ≤ N) (hE : E ≤ N ^ 2 / 2) (hG : G ≤ 2 * N) :
    N + B * (Real.sqrt K * Real.sqrt E + K * G) ≤ (1 + 3 * B) * K * N := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hsK : Real.sqrt K ≤ K :=
    (Real.sqrt_le_iff).2 ⟨hK0, le_self_pow₀ hK (by decide)⟩
  have hsE : Real.sqrt E ≤ N := (Real.sqrt_le_iff).2 ⟨hN, by linarith only [hE, sq_nonneg N]⟩
  have h1 := mul_le_mul hsK hsE (Real.sqrt_nonneg _) hK0
  have h2 := mul_le_mul_of_nonneg_left hG hK0
  have h3 := mul_le_mul_of_nonneg_right hK hN
  calc
    _ ≤ 1 * N + B * (K * N + K * (2 * N)) :=
      add_le_add (by rw [one_mul]) (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hB)
    _ ≤ K * N + B * (K * N + K * (2 * N)) := add_le_add h3 le_rfl
    _ = _ := by ring

/-- At unit discount, the signed positive-viscosity zero extensions have
Sobolev bounds at order `5/8`. The coefficient of `Kᵢ ‖f‖` is fixed
before the sample, sign, viscosity and load. -/
theorem exists_oplimit_viscous_smoothing {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (M : ℕ+) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (j : OmegaReg d gamma) (reverse : Bool) (i : ℕ)
      (_ : cellDyadicFactor hg j (originCube d M.val) i < ⊤)
      (nu : {r : ℝ // 0 < r}) (_ : (cellDyadicViscosity i).1 / 2 ≤ nu.1)
      (_ : nu.1 ≤ (cellDyadicViscosity i).1),
      let r := (3 : ℝ) ^ M.val
      let U := openCube (0 : Vec d) r
      let k := if reverse then killedNegateSample j else j
      ∀ f : ScalarL2 U,
        HasSobolevNormLE (5 / 8) (zeroExtend U
          (toL2 (killedResolvent hg k 0 r nu.2 zero_le_one f)))
          (B * (cellDyadicFactor hg j (originCube d M.val) i).toReal * ‖f‖) := by
  let Q := originCube d M.val
  let U : Opens (Vec d) := ⟨openCubeSet Q, isOpen_openCubeSet Q⟩
  let r := (3 : ℝ) ^ M.val
  have hSet : openCube (0 : Vec d) r = (U : Set (Vec d)) :=
    triadicCube_eq_cellpair_openCubeSet d M
  obtain ⟨B, hB, htest⟩ := exists_cellpair_gradient_negative_sobolev_le Q
    (a := 5 * gamma / 4) (θ := 3 / 8)
    (by linarith only [hg.1]) (by linarith only [hg.2])
    (by linarith only [hg.2]) (by norm_num)
  refine ⟨1 + 3 * B, by positivity, ?_⟩
  intro j reverse i hfin nu hlo hhi _ _ k f
  let K := (cellDyadicFactor hg j Q i).toReal
  have hK : 1 ≤ K := by
    have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
    exact (one_le_pow₀ hd).trans (cellprob_sq_dimension_le_dyadicFactor hg j Q i hfin.ne)
  obtain ⟨u, hu, hw⟩ := killedResolvent_exists_weak_lift hg k 0 r nu.2 zero_le_one f
  have hresult : ∀ (f' : ScalarL2 (U : Set (Vec d))) (u' : H10Function (U : Set (Vec d))),
      IsScalarForcedWeakSolution (fun x => nu.1 • (1 : Mat d) + anchoredStream hg k x)
        U (fun x => f' x - (1 : ℝ) * u'.toH1Function.toFun x) u'.toH1Function →
      HasSobolevNormLE (5 / 8) (zeroExtend U u'.toH1Function.toScalarL2)
        ((1 + 3 * B) * K * ‖f'‖) := by
    intro f' u' hw'
    let a := anchoredCellCoeff hg j (cubeDomain Q) nu reverse
    have ha (x : Vec d) : a.toCoeffField x = nu.1 • (1 : Mat d) + anchoredStream hg k x := by
      rw [anchoredCellCoeff_apply]
      cases reverse
      · rfl
      · exact congrArg (nu.1 • (1 : Mat d) + ·) (killed_anchoredStream_negate hg j x).symm
    have hQ : IsOpenBoundedConvexDomain (U : Set (Vec d)) :=
      hSet ▸ killed_openCube_domain (0 : Vec d) r
    obtain ⟨L, hL⟩ := killed_exists_viscous_ellipticity hQ nu.2
      (killed_anchoredStream_skew hg k) (killed_anchoredStream_continuous hg k).continuousOn
    have hwA : IsScalarForcedWeakSolution a.toCoeffField U
        (fun x => f' x - u'.toH1Function.toFun x) u'.toH1Function := by
      rw [funext ha]
      simpa only [one_mul] using hw'
    obtain ⟨J, hJ, hdiv⟩ := exists_oplimit_viscous_current hQ
      (show IsEllipticFieldOn nu.1 L U a.toCoeffField from (funext ha).symm ▸ hL) u' f' hwA
    have hcost (n : ℕ) (D : Homogenization.TriadicCube d) (hD : D ∈ descendantsAtDepth Q n) :=
      (cellBounds_of_finite_dyadicFactor hg j Q i hfin.ne nu hlo hhi ⟨n, D, hD⟩ reverse).2
    obtain ⟨C, hC, hsum⟩ := htest hg j nu reverse hK hcost u'.toH1Function J
    have henergy := oplimit_viscous_current_energy hg j Q nu reverse u'.toH1Function J hJ
    dsimp only at henergy hsum
    rw [henergy] at hsum
    have hsource : Real.sqrt (∫ x in openCubeSet Q, (J.1.2 x) ^ 2) = ‖J.1.2‖ := by
      rw [← Real.sqrt_sq (norm_nonneg J.1.2), ← real_inner_self_eq_norm_sq, L2.inner_def]
      congr 1
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => (sq _).trans (Real.inner_apply _ _).symm)
    rw [hsource] at hsum
    have hnorm := killedWeak_l2_bounds nu.2 one_pos
      (Filter.Eventually.of_forall (killed_anchoredStream_skew hg k)) f' u' hw'
    rw [inv_one, one_mul] at hnorm
    have hgrad : 2 * nu.1 * ‖u'.toH1Function.gradToHilbertVectorL2‖ ^ 2 ≤ ‖f'‖ ^ 2 / 2 := by
      norm_num at hnorm
      linarith only [hnorm.2]
    have hJnorm : ‖J.1.2‖ ≤ 2 * ‖f'‖ := by
      rw [hdiv]
      exact (norm_sub_le _ _).trans (by linarith only [hnorm.1])
    have hZ := hasSobolevNormLE_triadic_zeroExtend_of_gradient (d := d) M
    rw [show (triadicCube d M : Set (Vec d)) = (U : Set (Vec d)) from hSet] at hZ
    have hC' : ∀ i, HasSobolevNormLE (-3 / 8)
        ((openCubeSet Q).indicator (fun x => u'.toH1Function.grad x i)) (C i) := by
      rw [show (-3 / 8 : ℝ) = -(3 / 8) by ring]
      exact hC
    obtain ⟨p, q, hp, hq, hn⟩ := hZ u' C hC'
    exact ⟨p, q, hp, hq, hn.trans ((add_le_add hnorm.1 hsum).trans
      (oplimit_weak_smoothing_arithmetic K B ‖f'‖ _ _ hK hB (norm_nonneg _) hgrad hJnorm))⟩
  rw [← hSet] at hresult
  have h := hresult f u hw
  change HasSobolevNormLE (5 / 8) (zeroExtend _
    (toL2 (killedResolvent hg k 0 r nu.2 zero_le_one f))) _
  rwa [← hu, toL2_ofH10Function]

end SpontaneousStochasticity.CurrentOperatorLimit
