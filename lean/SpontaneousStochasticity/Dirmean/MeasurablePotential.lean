module

public import SpontaneousStochasticity.Interfaces.Dirmean
public import SpontaneousStochasticity.Resolvent.Killed.MeasurableClass
import SpontaneousStochasticity.Dirmean.Potential
import SpontaneousStochasticity.Resolvent.Killed.MeasurableVariational
import Homogenization.Book.Ch03.Theorems.PublicInternalBridges.H1Transport

/-! # Measurability of affine Dirichlet potentials and their gradients -/

public section

namespace SpontaneousStochasticity.Dirmean

open Homogenization MeasureTheory Interfaces.Dirmean
open Algsuperdiff.Section4.Support DivergenceFormProcess.Form ZeroTraceSobolev
open scoped InnerProductSpace

private theorem dirichlet_measurable_integral_pairing {d : ℕ} {S : Type*} [MeasurableSpace S]
    {A : S → CoeffField d} (hA : Measurable (Function.uncurry A)) (Q : Set (Vec d))
    {G H : Vec d → Vec d} (hG : AEStronglyMeasurable G (volumeMeasureOn Q))
    (hH : AEStronglyMeasurable H (volumeMeasureOn Q)) :
    Measurable (fun ω => ∫ x in Q, vecDot (matVecMul (A ω x) (G x)) (H x)) := by
  let g := hG.mk G
  let h := hH.mk H
  have hg (j : Fin d) : Measurable (fun p : S × Vec d => g p.2 j) :=
    (measurable_pi_apply j).comp (hG.stronglyMeasurable_mk.measurable.comp measurable_snd)
  have hh (i : Fin d) : Measurable (fun p : S × Vec d => h p.2 i) :=
    (measurable_pi_apply i).comp (hH.stronglyMeasurable_mk.measurable.comp measurable_snd)
  have hm : Measurable (fun p : S × Vec d => vecDot (matVecMul (A p.1 p.2) (g p.2)) (h p.2)) := by
    simp only [vecDot, matVecMul]
    refine Finset.measurable_sum _ fun i _ => Measurable.mul ?_ (hh i)
    refine Finset.measurable_sum _ fun j _ => Measurable.mul ?_ (hg j)
    exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hA)
  have he (ω : S) : (∫ x in Q, vecDot (matVecMul (A ω x) (G x)) (H x)) =
      ∫ x in Q, vecDot (matVecMul (A ω x) (g x)) (h x) := by
    apply integral_congr_ae
    filter_upwards [hG.ae_eq_mk, hH.ae_eq_mk] with x hx hy
    rw [hx, hy]
  simp_rw [he]
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict Q)).measurable

private theorem dirichlet_measurable_lift_residual {d : ℕ} [NeZero d] {S : Type*} [MeasurableSpace S]
    {Q : Set (Vec d)} (hQ : IsOpenBoundedConvexDomain Q)
    {A : S → CoeffField d} (hA : Measurable (Function.uncurry A)) (e : Vec d)
    (hG : ∀ ω, MemVectorL2 Q (fun x => matVecMul (A ω x) e)) (z v : ZeroTraceSobolev Q) :
    Measurable (fun ω => coefficientPairing (A ω) Q (gradient z) (gradient v) +
      ⟪toHilbertVectorL2OfVecField (hG ω), gradient v⟫_ℝ) := by
  obtain ⟨z₀, rfl⟩ := Resolvent.killed_exists_h10_lift hQ z
  obtain ⟨v₀, rfl⟩ := Resolvent.killed_exists_h10_lift hQ v
  have he (ω : S) :
      coefficientPairing (A ω) Q (gradient (ofH10Function z₀)) (gradient (ofH10Function v₀)) +
        ⟪toHilbertVectorL2OfVecField (hG ω), gradient (ofH10Function v₀)⟫_ℝ =
      (∫ x in Q, vecDot (matVecMul (A ω x) (z₀.toH1Function.grad x)) (v₀.toH1Function.grad x)) +
        ∫ x in Q, vecDot (matVecMul (A ω x) e) (v₀.toH1Function.grad x) := by
    rw [Resolvent.killed_coefficientPairing_lifts, gradient_ofH10Function,
      show v₀.gradToHilbertVectorL2 = toHilbertVectorL2OfVecField v₀.toH1Function.grad_memVectorL2 from rfl,
      inner_toHilbertVectorL2OfVecField_eq_integral]
  simp_rw [he]
  have hv := v₀.toH1Function.grad_memVectorL2.aestronglyMeasurable
  exact (dirichlet_measurable_integral_pairing hA Q z₀.toH1Function.grad_memVectorL2.aestronglyMeasurable hv).add
    (dirichlet_measurable_integral_pairing hA Q aestronglyMeasurable_const hv)

private theorem dirichlet_affine_trace_lift {d : ℕ} [NeZero d] {Q : Set (Vec d)}
    (hQ : IsOpenBoundedConvexDomain Q) {ν L : ℝ} (hν : 0 < ν)
    {A : CoeffField d} (ha : IsEllipticFieldOn ν L Q A) (e : Vec d)
    (hG : MemVectorL2 Q (fun x => matVecMul (A x) e)) :
    let b := Resolvent.killedLoadSolution hQ hν (le_refl 0) ha (0, toHilbertVectorL2OfVecField hG)
    ∃ (l : H1Function Q) (v : H10Function Q),
      (∀ x, l.toFun x = vecDot e x) ∧ (∀ x, l.grad x = e) ∧
      isDirichletCellPotential Q A e (l + v.toH1Function) ∧ ofH10Function v = b := by
  intro b
  let := hQ.isFiniteMeasure_restrict_volume
  let l := H1Function.affineOnIsSobolevRegularDomain hQ.isSobolevRegularDomain e
  have hl (x : Vec d) : l.toFun x = vecDot e x := H1Function.affineOnIsSobolevRegularDomain_apply _ _ _
  have hg (x : Vec d) : l.grad x = e := H1Function.affineOnIsSobolevRegularDomain_grad _ _ _
  obtain ⟨v, hv⟩ := Resolvent.killed_exists_h10_lift hQ b
  refine ⟨l, v, hl, hg, ⟨⟨l, hl, hg, v, fun _ => rfl, fun _ => rfl⟩, ?_⟩, hv⟩
  intro φ
  have h := (Resolvent.killedLoadSolution_spec hQ hν (le_refl 0) ha 0
    (toHilbertVectorL2OfVecField hG) b).mpr rfl (ofH10Function φ)
  rw [← hv, Resolvent.killed_coefficientPairing_lifts, gradient_ofH10Function,
    show φ.gradToHilbertVectorL2 = toHilbertVectorL2OfVecField φ.toH1Function.grad_memVectorL2 from rfl,
    inner_toHilbertVectorL2OfVecField_eq_integral] at h
  simp only [zero_mul, zero_add, inner_zero_left, zero_sub] at h
  have hInt := integrableOn_vecDot_of_memVectorL2 hG φ.toH1Function.grad_memVectorL2
  have hvInt := integrableOn_vecDot_of_memVectorL2
    (memVectorL2_matVecMul_of_isEllipticFieldOn ha v.toH1Function.grad_memVectorL2)
    φ.toH1Function.grad_memVectorL2
  simp only [H1Function.add_grad, hg, matVecMul_add, vecDot_add_left, Pi.zero_apply,
    vecDot_zero_left, integral_zero, neg_zero]
  rw [integral_add hInt hvInt, h, add_neg_cancel]

/-- Joint coefficient measurability gives measurable value and gradient
classes. The characterization applies to every affine-trace representative
of the solution. -/
theorem exists_dirichlet_measurable_classes {d : ℕ} [NeZero d] {S : Type*} [MeasurableSpace S]
    (n : ℤ) (ν : Set.Ioi (0 : ℝ)) (e : Vec d) (he : ‖HilbertVec.ofVec e‖ = 1)
    (A : S → CoeffField d) (hA : Measurable (Function.uncurry A))
    (hEll : ∀ ω, ∃ L, IsEllipticFieldOn ν L (openCube 0 ((3 : ℝ) ^ n)) (A ω)) :
    let Q := openCube (0 : Vec d) ((3 : ℝ) ^ n)
    ∃ (p : S → ScalarL2 Q) (g : S → HilbertVectorL2 Q),
      Measurable p ∧ Measurable g ∧
      ∀ ω (w : H1Function Q), isDirichletCellPotential Q (A ω) e w →
        w.toScalarL2 = p ω ∧
        (fun x => HilbertVec.ofVec (w.grad x)) =ᵐ[volumeMeasureOn Q] (g ω : Vec d → HilbertVec d) := by
  intro Q
  let hQ := Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ n)
  let := hQ.isFiniteMeasure_restrict_volume
  let ℓ := H1Function.affineOnIsSobolevRegularDomain hQ.isSobolevRegularDomain e
  have hℓ (x : Vec d) : ℓ.grad x = e := H1Function.affineOnIsSobolevRegularDomain_grad _ _ _
  choose L hL using hEll
  have hG (ω : S) : MemVectorL2 Q (fun x => matVecMul (A ω x) e) := by
    simpa only [hℓ] using memVectorL2_matVecMul_of_isEllipticFieldOn (hL ω) ℓ.grad_memVectorL2
  let b (ω : S) := Resolvent.killedLoadSolution hQ ν.2 (le_refl 0) (hL ω)
    (0, toHilbertVectorL2OfVecField (hG ω))
  let R (ω : S) (z v : ZeroTraceSobolev Q) :=
    coefficientPairing (A ω) Q (gradient z) (gradient v) +
      ⟪toHilbertVectorL2OfVecField (hG ω), gradient v⟫_ℝ
  have hb : Measurable b := by
    apply Resolvent.killed_measurable_variational (R := R)
    · exact dirichlet_measurable_lift_residual hQ hA e hG
    · intro ω
      refine ⟨shiftedBilin (hL ω) 0, Resolvent.killed_shiftedBilin_coercive hQ ν.2 le_rfl (hL ω), ?_⟩
      intro z v
      have hs := (Resolvent.killedLoadSolution_spec hQ ν.2 le_rfl (hL ω)
        0 (toHilbertVectorL2OfVecField (hG ω)) (b ω)).mpr rfl v
      simp only [zero_mul, zero_add, inner_zero_left, zero_sub] at hs
      change coefficientPairing (A ω) Q (gradient (b ω)) (gradient v) =
        -⟪toHilbertVectorL2OfVecField (hG ω), gradient v⟫_ℝ at hs
      rw [map_sub, sub_apply, shiftedBilin_apply, shiftedBilin_apply]
      simp only [zero_mul, zero_add, hs, sub_neg_eq_add, R]
  let p := fun ω => ℓ.toScalarL2 + toL2 (b ω)
  let g := fun ω => toHilbertVectorL2OfVecField ℓ.grad_memVectorL2 + gradient (b ω)
  refine ⟨p, g, measurable_const.add (toL2.continuous.measurable.comp hb),
    measurable_const.add (gradient.continuous.measurable.comp hb), ?_⟩
  intro ω w hw
  obtain ⟨l, v, hl, hle, hv, hbv⟩ := dirichlet_affine_trace_lift hQ ν.2 (hL ω) e (hG ω)
  change ofH10Function v = b ω at hbv
  obtain ⟨s, _, huniq⟩ := dirichletCellPotentialExistsUnique d n ν.1 (L ω) ν.2 (A ω) (hL ω) e he
  have hval : w.toScalarL2 = (l + v.toH1Function).toScalarL2 :=
    (huniq w.toScalarL2 ⟨w, rfl, hw⟩).trans
      (huniq (l + v.toH1Function).toScalarL2 ⟨_, rfl, hv⟩).symm
  have hℓ' : l.toScalarL2 = ℓ.toScalarL2 := by
    apply Lp.ext
    filter_upwards [l.coeFn_toScalarL2, ℓ.coeFn_toScalarL2] with x hx hxe
    rw [hx, hxe, hl, H1Function.affineOnIsSobolevRegularDomain_apply, vecDot]
  refine ⟨hval.trans ?_, ?_⟩
  · rw [H1Function.toScalarL2_add, hℓ', ← toL2_ofH10Function, hbv]
  · have hae : w.toFun =ᵐ[volumeMeasureOn Q] (l + v.toH1Function).toFun :=
      w.coeFn_toScalarL2.symm.trans (hval ▸ (l + v.toH1Function).coeFn_toScalarL2)
    have hgrad := Homogenization.Book.Ch03.H1Function.grad_ae_eq_of_toFun_ae_eq hQ.isOpen hae
    have hg₁ := coeFn_toHilbertVectorL2OfVecField ℓ.grad_memVectorL2
    have hg₂ : (gradient (b ω) : Vec d → HilbertVec d) =ᵐ[volumeMeasureOn Q]
        fun x => HilbertVec.ofVec (v.toH1Function.grad x) := by
      rw [← hbv, gradient_ofH10Function]
      exact coeFn_toHilbertVectorL2OfVecField _
    filter_upwards [hgrad, hg₁, hg₂, Lp.coeFn_add
      (toHilbertVectorL2OfVecField ℓ.grad_memVectorL2) (gradient (b ω))] with x hx h₁ h₂ h₃
    change HilbertVec.ofVec (w.grad x) = (g ω : Vec d → HilbertVec d) x
    rw [hx, H1Function.add_grad]
    change (HilbertVec.ofVecL d) (l.grad x + v.toH1Function.grad x) = _
    rw [hle, ← hℓ x]
    rw [map_add, show (g ω : Vec d → HilbertVec d) x = _ from h₃, Pi.add_apply, h₁, h₂]
    rfl

end SpontaneousStochasticity.Dirmean
