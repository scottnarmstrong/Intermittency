module
public import QuenchedIntermittencyChallenges.Bridge.SharedDefs
public import LagrangianIntermittency.Frozen.Defs.continuousSolution
public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
public import SpontaneousStochasticity.Brown.Path
import LagrangianIntermittency.Frozen.continuousSolution_eq
import LagrangianIntermittency.Frozen.existsUnique_isContinuousRep_cube
import LagrangianIntermittency.Frozen.cutoffDiffusion_spec
import LagrangianIntermittency.Frozen.coeffField_eq_anchoredStream_truncateShells
import AnomalousScaling.Exports.LagrangianP2Reg
import AnomalousScaling.Exports.HomogenizationP3
import SpontaneousStochasticity.Frozen.OmegaRegProperties
import SpontaneousStochasticity.Resolvent.Killed.Variational
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! # Diffusion and Wiener laws -/
@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittencyChallenge
noncomputable section

namespace Bridge

open Algsuperdiff.Frozen.Assumptions (ShellField)
open Algsuperdiff.Section3 (ABKModel)
open MarkovProcess (ContinuousPath SubMarkovKernelSemigroup)
open SpontaneousStochasticity (IsStrongMarkovPathFamily IsViscousPathFamily PathLaw)
open Homogenization (H1Function H10Function)
open DivergenceFormProcess.Form (IsScalarForcedWeakSolution)

variable {d : ℕ} {P : Measure (Env d)} {γ cstar ν : ℝ}

private theorem isH10_of_ae_value {U : Set (Vec d)} {u v : Vec d → ℝ} {D : Vec d → Vec d}
    (huv : u =ᵐ[volume.restrict U] v) (hu : IsH10 U u D) : IsH10 U v D := by
  obtain ⟨hu, hD, φ, hφ, hlim, hgrad⟩ := hu
  exact ⟨hu.ae_eq huv, hD, φ, hφ, hlim.congr fun n ↦ eLpNorm_congr_ae
    (huv.mono fun x hx ↦ congrArg (φ n x - ·) hx), hgrad⟩

private theorem inPast_iff (t : ℝ≥0) (A : Set (Path d)) :
    InPast t A ↔ MeasurableSet[ContinuousPath.canonicalFiltration t] A := by
  have h : (⨆ s ∈ Set.Iic t, MeasurableSpace.comap (fun w : Path d ↦ w s) inferInstance) =
      ContinuousPath.canonicalFiltration (alpha := Vec d) t :=
    (iSup_subtype'' (Set.Iic t) _).symm
  exact Eq.to_iff (congrArg (fun m ↦ @MeasurableSet _ m A) h)

private theorem iSup_canonicalFiltration :
    ⨆ t : ℝ≥0, ContinuousPath.canonicalFiltration (alpha := Vec d) t =
      borel (Path d) := by
  apply le_antisymm (iSup_le fun t ↦ ContinuousPath.canonicalFiltration.le t)
  refine ContinuousMap.borel_eq_iSup_comap_eval.le.trans
    (iSup_le fun t ↦ le_iSup_of_le t ?_)
  have hb : (inferInstance : MeasurableSpace (Vec d)) = borel (Vec d) :=
    BorelSpace.measurable_eq
  rw [← hb]
  exact (ContinuousPath.measurable_coordinateProcess_canonicalFiltration
    (alpha := Vec d) t).comap_le

/-- Evaluation at a fixed time gives the transition kernel. The restart identity at
deterministic times gives the semigroup law. -/
private theorem isStrongMarkov_iff (L : Vec d → PathLaw d) :
    IsStrongMarkov (fun x ↦ (L x).toMeasure) ↔
      ∃ K : SubMarkovKernelSemigroup (Vec d), IsStrongMarkovPathFamily L K := by
  let e (t : ℝ≥0) : Path d → Vec d := ContinuousPath.eval t
  have he (t : ℝ≥0) : Measurable (e t) :=
    ContinuousPath.measurable_coordinateProcess t
  constructor
  · rintro ⟨hL, hp, hrestart⟩
    let k (t : ℝ≥0) : Kernel (Vec d) (Vec d) :=
      ⟨fun x ↦ (L x).toMeasure.map (e t), (Measure.measurable_map _ (he t)).comp hL⟩
    have hmass (t : ℝ≥0) (x : Vec d) : k t x Set.univ = 1 := by
      change ((L x).toMeasure.map (e t)) Set.univ = 1
      rw [Measure.map_apply (he t) MeasurableSet.univ, Set.preimage_univ, measure_univ]
    let K : SubMarkovKernelSemigroup (Vec d) := {
      kernel := k
      measurable_kernel := by
        apply Measure.measurable_of_measurable_coe
        intro B hB
        change Measurable (fun p : ℝ≥0 × Vec d ↦ ((L p.2).toMeasure.map (e p.1)) B)
        simp_rw [fun t (x : Vec d) ↦ Measure.map_apply (μ := (L x).toMeasure) (he t) hB]
        let l : Kernel (ℝ≥0 × Vec d) (Path d) :=
          ⟨fun p ↦ (L p.2).toMeasure, hL.comp measurable_snd⟩
        let : IsMarkovKernel l := ⟨fun p ↦ by
          change IsProbabilityMeasure (L p.2).toMeasure
          infer_instance⟩
        have hpre (p : ℝ≥0 × Vec d) :
            (L p.2).toMeasure (e p.1 ⁻¹' B) =
              ∫⁻ w, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w p.1) ∂l p := by
          rw [← lintegral_indicator_one (he p.1 hB)]
          rfl
        simp_rw [hpre]
        apply Measurable.lintegral_kernel_prod_right (κ := l)
        exact (measurable_const.indicator hB).comp
          (continuous_eval.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))).measurable
      kernel_zero := by
        apply Kernel.ext
        intro x
        change (L x).toMeasure.map (fun p ↦ p 0) = Measure.dirac x
        rw [Measure.map_congr (hp x).2, Measure.map_const, measure_univ, one_smul]
      kernel_add := by
        intro s t
        apply Kernel.ext
        intro x
        have hstop (u : ℝ≥0) : InPast u {w : Path d | (s : ℝ≥0∞) ≤ u} := by
          rw [inPast_iff]
          by_cases h : s ≤ u
          · simp [h]
          · simp [h]
        have hr := hrestart x (fun _ ↦ (s : ℝ≥0∞)) Set.univ MeasurableSet.univ hstop
          (by simpa only [Set.univ_inter] using hstop)
        change ((L x).toMeasure.restrict (Set.univ ∩ {w | (s : ℝ≥0∞) < ⊤})).map
          (ContinuousPath.shift s) =
            ((L x).toMeasure.restrict (Set.univ ∩ {w | (s : ℝ≥0∞) < ⊤})).bind
              (fun w ↦ (L (e s w)).toMeasure) at hr
        simp only [ENNReal.coe_lt_top, Set.ofPred_true, Set.inter_univ, Measure.restrict_univ] at hr
        have hr' := congrArg (Measure.map (e t)) hr
        rw [Measure.map_map (he t) (ContinuousPath.measurable_shift_fixed s)] at hr'
        rw [Kernel.comp_apply]
        change (L x).toMeasure.map (e (s + t)) =
          ((L x).toMeasure.map (e s)).bind fun y ↦ (L y).toMeasure.map (e t)
        rw [show e (s + t) = e t ∘ ContinuousPath.shift s from rfl, hr']
        ext B hB
        have hbind : Measurable (fun w ↦ (L (e s w)).toMeasure) := hL.comp (he s)
        have hbind' : Measurable (fun y ↦ (L y).toMeasure.map (e t)) := (k t).measurable
        rw [Measure.map_apply (he t) hB, Measure.bind_apply (he t hB) hbind.aemeasurable,
          Measure.bind_apply hB hbind'.aemeasurable]
        refine Eq.trans ?_ (lintegral_map ((Measure.measurable_coe hB).comp hbind') (he s)).symm
        exact lintegral_congr fun w ↦ (Measure.map_apply (he t) hB).symm
      isSubMarkovKernel := fun t x ↦ (hmass t x).le }
    refine ⟨K, hL.subtype_mk, hmass, fun x ↦ ?_, fun _ _ ↦ rfl, ?_⟩
    · exact (mem_ae_iff_prob_eq_one (measurableSet_eq_fun (he 0) measurable_const)).1 (hp x).2
    · intro x τ hτ A hA
      obtain ⟨hA, hAt⟩ := (hτ.measurableSet A).mp hA
      rw [iSup_canonicalFiltration] at hA
      exact hrestart x τ A hA (fun t ↦ (inPast_iff t _).2 (hτ t))
        (fun t ↦ (inPast_iff t _).2 (hAt t))
  · rintro ⟨K, hL, _, hstart, _, hrestart⟩
    refine ⟨measurable_subtype_coe.comp hL, fun x ↦ ⟨inferInstance, ?_⟩, ?_⟩
    · exact (mem_ae_iff_prob_eq_one (measurableSet_eq_fun (he 0) measurable_const)).2 (hstart x)
    · intro x τ A hA hτ hAt
      have hτ' : IsStoppingTime ContinuousPath.canonicalFiltration τ :=
        fun t ↦ (inPast_iff t _).1 (hτ t)
      exact hrestart x τ hτ' A ((hτ'.measurableSet A).2
        ⟨iSup_canonicalFiltration.symm ▸ hA, fun t ↦ (inPast_iff t _).1 (hAt t)⟩)

private def asTestH10 {Q : Set (Vec d)} (hQ : IsOpen Q)
    {φ : Vec d → ℝ} (hφ : IsTest Q φ) : H10Function Q where
  toH1Function := H1Function.ofContDiff hQ (hφ.1.of_le (by simp)) hφ.2.1
  approx := fun _ ↦ φ
  approx_smooth := fun _ ↦ hφ.1
  approx_hasCompactSupport := fun _ ↦ hφ.2.1
  approx_support_subset := fun _ ↦ hφ.2.2
  tendsto_approx := by
    change Tendsto (fun _ : ℕ ↦ eLpNorm (fun x ↦ φ x - φ x) 2 (volume.restrict Q)) atTop (𝓝 0)
    simp only [sub_self, ← Pi.zero_def, eLpNorm_zero]
    exact tendsto_const_nhds
  tendsto_approx_grad := by
    intro i
    change Tendsto (fun _ : ℕ ↦ eLpNorm
      (fun x ↦ grad φ x i - grad φ x i) 2 (volume.restrict Q)) atTop (𝓝 0)
    simp only [sub_self, ← Pi.zero_def, eLpNorm_zero]
    exact tendsto_const_nhds

/-- Extend the scalar weak equation from smooth tests by the defining (H^1_0) approximation. -/
private theorem scalarForced_iff_tests {Q : Set (Vec d)} (hQ : IsOpen Q)
    {a : Vec d → Mat d} (ha : AnomalousScaling.IsUniformlyElliptic Q a)
    (u : H10Function Q) {g : Vec d → ℝ} (hg : MemLp g 2 (volume.restrict Q)) :
    IsScalarForcedWeakSolution a Q g u.toH1Function ↔
      ∀ φ, IsTest Q φ →
        ∫ x in Q, -(g x) * φ x + (a x *ᵥ u.toH1Function.grad x) ⬝ᵥ grad φ x = 0 := by
  let F : Vec d → Vec d := fun x ↦ a x *ᵥ u.toH1Function.grad x
  have hF (i : Fin d) : MemLp (fun x ↦ F x i) 2 (volume.restrict Q) := by
    change MemLp (fun x ↦ ∑ j, a x i j * u.toH1Function.grad x j) 2 _
    exact memLp_finsetSum _ fun j _ ↦ (ha.1 i j).fun_mul (u.toH1Function.gradMemL2 j)
  have hprod (v : H1Function Q) (i : Fin d) :
      Integrable (fun x ↦ v.grad x i * F x i) (volume.restrict Q) :=
    (v.gradMemL2 i).integrable_mul (hF i)
  have hload (v : H1Function Q) : Integrable (fun x ↦ g x * v.toFun x) (volume.restrict Q) :=
    hg.integrable_mul v.memL2
  have hpair (v : H1Function Q) :
      (∫ x in Q, -(g x) * v.toFun x + F x ⬝ᵥ v.grad x) =
        -(∫ x in Q, g x * v.toFun x) + ∑ i, ∫ x in Q, v.grad x i * F x i := by
    simp only [dotProduct, mul_comm (F _ _), neg_mul]
    calc
      _ = (∫ x in Q, -(g x * v.toFun x)) + ∫ x in Q, ∑ i, v.grad x i * F x i :=
        integral_add (hload v).neg (integrable_finsetSum Finset.univ fun i _ ↦ hprod v i)
      _ = _ := by rw [integral_neg, integral_finsetSum _ fun i _ ↦ hprod v i]
  have hweak (v : H10Function Q) :
      ((∫ x in Q, F x ⬝ᵥ v.toH1Function.grad x) = ∫ x in Q, g x * v.toH1Function.toFun x) ↔
        (∫ x in Q, -(g x) * v.toH1Function.toFun x + F x ⬝ᵥ v.toH1Function.grad x) = 0 := by
    rw [hpair]
    simp only [dotProduct, mul_comm (F _ _)]
    rw [integral_finsetSum _ fun i _ ↦ hprod v.toH1Function i]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  constructor
  · intro h φ hφ
    exact (hweak (asTestH10 hQ hφ)).1 (h.2 _)
  · intro h
    refine ⟨hg, fun v ↦ (hweak v).2 ?_⟩
    let vₙ (n : ℕ) := (asTestH10 hQ
      ⟨v.approx_smooth n, v.approx_hasCompactSupport n, v.approx_support_subset n⟩).toH1Function
    have hp (i : Fin d) :=
      Homogenization.tendsto_setIntegral_mul_of_tendsto_eLpNorm_two (hF i)
        (fun n ↦ (vₙ n).gradMemL2 i) (v.toH1Function.gradMemL2 i) (v.tendsto_approx_grad i)
    have hg' := Homogenization.tendsto_setIntegral_mul_of_tendsto_eLpNorm_two hg
      (fun n ↦ (vₙ n).memL2) v.toH1Function.memL2 v.tendsto_approx
    simp only [mul_comm _ (g _)] at hg'
    have hlim := hg'.neg.add (tendsto_finsetSum Finset.univ fun i _ ↦ hp i)
    rw [← hpair v.toH1Function] at hlim
    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n ↦ ?_)
    rw [← hpair (vₙ n)]
    exact (h _ ⟨v.approx_smooth n, v.approx_hasCompactSupport n, v.approx_support_subset n⟩).symm

private theorem scalarForced_add_skew {Q : Set (Vec d)} {a : Vec d → Mat d}
    {C : Mat d} (hC : C.transpose = -C) (u : H1Function Q) (g : Vec d → ℝ) :
    IsScalarForcedWeakSolution (fun x ↦ a x + C) Q g u ↔
      IsScalarForcedWeakSolution a Q g u := by
  have h := fun v : H10Function Q ↦
    Algsuperdiff.Section4.Provider.ExcessDecay.integral_vecDot_matVecMul_sub_const_eq_of_skew
      (fun x ↦ a x + C) hC u v
  simp only [add_sub_cancel_right] at h
  exact and_congr_right fun _ ↦ forall_congr' fun v ↦ by rw [h v]

private theorem openCube_eq (z : Vec d) (r : ℝ) :
    {x | ∀ i, |x i - z i| < r / 2} = SpontaneousStochasticity.openCube z r := by
  ext x
  simp only [Set.mem_ofPred_eq, SpontaneousStochasticity.openCube, Set.mem_pi, Set.mem_univ,
    true_implies, Set.mem_Ioo, abs_lt]
  exact forall_congr' fun i ↦ by constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

private def occupation (Q : Set (Vec d)) (lam : ℝ) (f : Vec d → ℝ) (w : Path d) : ℝ :=
  ∫ t in {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < exitTime Q w},
    Real.exp (-lam * t) * f (w t.toNNReal)

private theorem occupation_congr {Q : Set (Vec d)} (lam : ℝ) {f g : Vec d → ℝ}
    (hfg : Set.EqOn f g Q) (w : Path d) : occupation Q lam f w = occupation Q lam g w := by
  apply setIntegral_congr_fun
  · exact measurableSet_Ici.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
  · intro t ht
    have hw : w t.toNNReal ∈ Q := by
      by_contra hn
      exact ht.2.not_ge ((show exitTime Q w ≤ (t.toNNReal : ℝ≥0∞) from
        sInf_le ⟨t.toNNReal, rfl, hn⟩))
    exact congrArg (Real.exp (-lam * t) * ·) (hfg hw)

private def extendDatum (Q : Set (Vec d)) (f : Q →ᵇ ℝ) : Vec d → ℝ := by
  classical exact fun x ↦ if hx : x ∈ Q then f ⟨x, hx⟩ else 0

private theorem extendDatum_memLp {Q : Set (Vec d)} (hQ : IsOpen Q)
    (hb : Bornology.IsBounded Q) (f : Q →ᵇ ℝ) :
    MemLp (extendDatum Q f) 2 (volume.restrict Q) := by
  classical
  let : IsFiniteMeasure (volume.restrict Q) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hb.measure_lt_top⟩
  have hm : Measurable (extendDatum Q f) :=
    f.continuous.measurable.dite measurable_const hQ.measurableSet
  refine (memLp_const ‖f‖).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) hQ.measurableSet] with x hx
  simpa only [extendDatum, dite_eq_left hx] using f.norm_coe_le_norm ⟨x, hx⟩

/-- The two killed resolvents use the same path integral. The constant skew shift in
the coefficient cancels in the weak equation. -/
private theorem isDiffusion_iff_viscous {ν γ : ℝ} (hν : 0 < ν)
    (hγ : 0 < γ ∧ γ ≤ 1 / 32) (m : ℤ) {ω : ℤ → ShellField d}
    (hω : ω ∈ SpontaneousStochasticity.OmegaReg d γ) (L : Vec d → PathLaw d) :
    IsDiffusion (AnomalousScaling.coeffField ν m ω) (fun x ↦ (L x).toMeasure) ↔
      IsViscousPathFamily hγ ⟨LagrangianIntermittency.truncateShells m ω,
        LagrangianIntermittency.truncateShells_mem_omegaReg m hω⟩ ⟨ν, hν⟩ L := by
  classical
  obtain ⟨C, hC, hcoeff⟩ := LagrangianIntermittency.coeffField_eq_anchoredStream_truncateShells
    hγ ν m hω
  let a := AnomalousScaling.coeffField ν m ω
  let b : Vec d → Mat d := fun x ↦ ν • (1 : Mat d) + SpontaneousStochasticity.anchoredStream hγ
    ⟨LagrangianIntermittency.truncateShells m ω, LagrangianIntermittency.truncateShells_mem_omegaReg m hω⟩ x
  have hgauge {Q : Set (Vec d)} (u : H1Function Q) (g : Vec d → ℝ) :
      IsScalarForcedWeakSolution a Q g u ↔ IsScalarForcedWeakSolution b Q g u := by
    rw [show a.toFun = fun x ↦ b x + C from funext hcoeff]
    exact scalarForced_add_skew hC u g
  unfold IsDiffusion IsViscousPathFamily
  rw [isStrongMarkov_iff]
  apply and_congr_right
  intro _
  simp_rw [openCube_eq]
  refine forall_congr' fun z ↦ forall_congr' fun r ↦ forall_congr' fun _ ↦ ?_
  let Q := SpontaneousStochasticity.openCube z r
  have hQ := SpontaneousStochasticity.Resolvent.killed_openCube_domain z r
  have hb := hQ.2.1.isBounded
  have ha := AnomalousScaling.coeffField_isUniformlyElliptic hν m ω hb
  apply and_congr_right
  intro _
  refine forall_congr' fun lam ↦ ?_
  let res (g : Vec d → ℝ) : Vec d → ℝ :=
    Q.indicator fun x ↦ ∫ w, occupation Q lam g w ∂(L x).toMeasure
  constructor
  · intro h hlam f
    let g := extendDatum Q f
    let v := res g
    obtain ⟨hcont, D, hD, htest⟩ := h g hlam
      (by
        rw [continuousOn_iff_continuous_domRestrict]
        change Continuous (Q.domRestrict g)
        have heq : Q.domRestrict g = f := by
          funext x
          exact dite_eq_left x.2
        rw [heq]
        exact f.continuous)
      ⟨‖f‖, fun x hx ↦ by
        rw [show g x = f ⟨x, hx⟩ from dite_eq_left hx, ← Real.norm_eq_abs]
        exact f.norm_coe_le_norm ⟨x, hx⟩⟩
    obtain ⟨u, hval, hgrad⟩ := (isH10_iff hQ.isOpen).1 hD
    let vc : C(closure Q, ℝ) := ⟨fun x ↦ v x, hcont.comp continuous_subtype_val⟩
    refine ⟨u, vc, fun x hx ↦ ?_, Eventually.of_forall fun x _ ↦ congrFun hval x, ?_, ?_⟩
    · change v x = 0
      exact Set.indicator_of_notMem hx _
    · apply (hgauge _ _).1
      apply (scalarForced_iff_tests hQ.isOpen ha u
        ((extendDatum_memLp hQ.1 hb f).sub
          (u.toH1Function.memL2.const_smul lam))).2
      change ∀ φ, IsTest Q φ →
        ∫ x in Q, -(g x - lam * u.toH1Function.toFun x) * φ x +
          (a x *ᵥ u.toH1Function.grad x) ⬝ᵥ grad φ x = 0
      simpa only [hval, hgrad, neg_sub] using htest
    · intro x hx
      change v x = ∫ w, occupation Q lam g w ∂(L x).toMeasure
      exact Set.indicator_of_mem hx _
  · intro h f hlam hf ⟨C, hC⟩
    let fc : Q →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
      ⟨fun x ↦ f x, hf.domRestrict⟩ (2 * C) (fun x y ↦ by
        rw [Real.dist_eq]
        exact (abs_sub_le (f x) 0 (f y)).trans (by
          rw [sub_zero, abs_sub_comm 0, sub_zero, two_mul]
          exact add_le_add (hC x x.2) (hC y y.2)))
    obtain ⟨u, vc, hzero, hae, hweak, hocc⟩ := h hlam fc
    obtain ⟨e, he⟩ := ContinuousMap.exists_restrict_eq (s := closure Q) isClosed_closure vc
    have heval (x : Vec d) (hx : x ∈ closure Q) : e x = vc ⟨x, hx⟩ :=
      DFunLike.congr_fun he ⟨x, hx⟩
    let v : Vec d → ℝ := Q.indicator e
    have hcont : Continuous v := by
      refine continuous_indicator ?_ e.continuous.continuousOn
      intro x hx
      exact (heval x hx.1).trans (hzero ⟨x, hx.1⟩ (by
        rw [frontier, hQ.isOpen.interior_eq] at hx
        exact hx.2))
    have hres : v = res f := by
      funext x
      change v x = Q.indicator (fun y ↦ ∫ w, occupation Q lam f w ∂(L y).toMeasure) x
      by_cases hx : x ∈ Q
      · rw [show v x = e x from Set.indicator_of_mem hx _, Set.indicator_of_mem hx,
          heval x (subset_closure hx), hocc x hx]
        exact integral_congr_ae (Eventually.of_forall fun w ↦
          occupation_congr lam (f := extendDatum Q fc) (g := f)
            (fun y hy ↦ show extendDatum Q fc y = f y from dite_eq_left hy) w)
      · simp only [v, Set.indicator_of_notMem hx]
    change Continuous (res f) ∧ ∃ Dv, IsH10 Q (res f) Dv ∧
      ∀ φ, IsTest Q φ → ∫ x in Q, (lam * res f x - f x) * φ x + (a x *ᵥ Dv x) ⬝ᵥ grad φ x = 0
    rw [← hres]
    have hav : u.toH1Function.toFun =ᵐ[volume.restrict Q] v := by
      filter_upwards [hae, ae_restrict_mem (μ := volume) hQ.isOpen.measurableSet] with x hx hxQ
      exact (hx (subset_closure hxQ)).trans
        ((Set.indicator_of_mem hxQ (⇑e)).trans (heval x (subset_closure hxQ))).symm
    refine ⟨hcont, u.toH1Function.grad, isH10_of_ae_value hav
      ((isH10_iff hQ.isOpen).2 ⟨u, rfl, rfl⟩), fun φ hφ ↦ ?_⟩
    have htest := (scalarForced_iff_tests hQ.isOpen ha u
      ((extendDatum_memLp hQ.1 hb fc).sub
        (u.toH1Function.memL2.const_smul lam))).1 ((hgauge _ _).2 hweak) φ hφ
    refine (integral_congr_ae ?_).trans htest
    filter_upwards [hav, ae_restrict_mem (μ := volume) hQ.isOpen.measurableSet] with x hx hxQ
    change (lam * v x - f x) * φ x + (a x *ᵥ u.toH1Function.grad x) ⬝ᵥ grad φ x =
      -(extendDatum Q fc x - lam * u.toH1Function.toFun x) * φ x +
        (a x *ᵥ u.toH1Function.grad x) ⬝ᵥ grad φ x
    rw [hx, neg_sub, show extendDatum Q fc x = f x from dite_eq_left hxQ]

section
variable (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hc : 0 < cstar) (hν : 0 < ν)
  (hP : IsShellModel P γ cstar)
include hd hγ hc hν hP

theorem ae_mem_omegaReg (hγ' : γ ≤ 1 / 32) :
    ∀ᵐ ω ∂P, envEquiv ω ∈ SpontaneousStochasticity.OmegaReg d γ := by
  let M := toModel hd hγ hc hν hP
  have hγ₀ : 0 < γ ∧ γ ≤ 1 / 4 := ⟨hγ.1, hγ'.trans (by norm_num)⟩
  have hlaw : SpontaneousStochasticity.ShellLaw d γ cstar M.P :=
    ⟨M.shellPrefix, M.J1, M.J2, M.J3, M.J4,
      (isShellModel_toModel hd hγ₀ hc one_pos hP).2.1⟩
  obtain ⟨hm, hp, _⟩ := SpontaneousStochasticity.omegaReg_properties M.P hlaw
  exact ae_of_lib hd hγ hc hν hP ((mem_ae_iff_prob_eq_one hm).2 hp)

theorem ae_isDiffusion_iff (hγ' : 0 < γ ∧ γ ≤ 1 / 32) (m : ℤ) :
    ∀ᵐ ω ∂P, ∀ L : Vec d → Measure (Path d), IsDiffusion (coeffField ν m ω) L ↔
      L = fun x ↦ (LagrangianIntermittency.cutoffDiffusion hd hγ' ⟨ν, hν⟩ m (envEquiv ω)
        x).toMeasure := by
  filter_upwards [ae_coeffField hd hγ hc hP, ae_mem_omegaReg hd hγ hc hν hP hγ'.2]
    with ω hcoeff hreg L
  rw [← funext (hcoeff ν m)]
  obtain ⟨hcutoff, huniq⟩ := (LagrangianIntermittency.cutoffDiffusion_spec hd hγ' ⟨ν, hν⟩
    m (envEquiv ω)).1 hreg
  refine ⟨fun h ↦ ?_, fun h ↦ h.symm ▸ (isDiffusion_iff_viscous hν hγ' m hreg _).2 hcutoff⟩
  let L' : Vec d → PathLaw d := fun x ↦ ⟨L x, (h.1.2.1 x).1⟩
  exact congrArg (fun l : Vec d → PathLaw d ↦ fun x ↦ (l x).toMeasure)
    (huniq L' ((isDiffusion_iff_viscous hν hγ' m hreg L').1 h))

theorem ae_continuousSolution (m : ℤ) : ∀ᵐ ω ∂P, ∀ ξ : Vec d, continuousSolution ν m ξ ω =
    LagrangianIntermittency.continuousSolution (toModel hd hγ hc hν hP) m ξ (envEquiv ω) := by
  let M := toModel hd hγ hc hν hP
  let := AnomalousScaling.neZero_of_model M
  filter_upwards [ae_coeffField hd hγ hc hP] with ω hω ξ
  let U := AnomalousScaling.cube (0 : Vec d) m
  let a := AnomalousScaling.coeffField M.nu m (envEquiv ω)
  let hU := AnomalousScaling.cube_isDomain (0 : Vec d) m
  let ha := AnomalousScaling.coeffField_isUniformlyElliptic M.nu_pos m (envEquiv ω) hU.2.1
  have hcoeff : (fun x ↦ a x) = coeffField ν m ω := funext (hω ν m)
  have hcube : U = cube (0 : Vec d) m := (cube_eq 0 m).symm
  obtain ⟨u, hu, _⟩ := LagrangianIntermittency.existsUnique_isContinuousRep_cube M m 0 m ξ
    (envEquiv ω)
  let D := AnomalousScaling.solutionGrad U hU a ha ξ 0
  have hs := isSolution_lib hU ha ξ
  have hsol : IsSolution U (fun x ↦ a x) ξ (u, D) := by
    refine ⟨isH10_of_ae_value ?_ hs.1, hs.2⟩
    exact hu.2.2.symm.mono fun x hx ↦ congrArg (· - ξ ⬝ᵥ x) hx
  have huv : IsContinuousSolution ν m ξ ω u := by
    refine ⟨hu.1, ?_, D, ?_⟩
    · rw [← hcube]
      exact hu.2.1
    · rw [← hcoeff, ← hcube]
      exact hsol
  have hchosen := Classical.epsilon_spec (p := IsContinuousSolution ν m ξ ω) ⟨u, huv⟩
  change IsContinuousSolution ν m ξ ω (continuousSolution ν m ξ ω) at hchosen
  obtain ⟨hcont, hout, D', hD'⟩ := hchosen
  rw [← hcoeff, ← hcube] at hD'
  exact (LagrangianIntermittency.continuousSolution_eq M (m := m) (ξ := ξ) (ω := envEquiv ω)
    ⟨hcont, fun x hx ↦ hout x (fun h ↦ hx ((cube_eq 0 m) ▸ h)),
      (Bridge.IsSolution.ae_eq hU ha hD').1⟩).symm

end

private def pathCoordinates (w : Path d) (i : Fin d) (t : ℝ≥0) : ℝ := w t i

private theorem measurable_pathCoordinates : Measurable (pathCoordinates (d := d)) :=
  .of_eval fun i ↦ .of_eval fun t ↦
    (measurable_pi_apply i).comp (MarkovProcess.ContinuousPath.measurable_coordinateProcess t)

private theorem measurable_pathCoordinate (i : Fin d) :
    Measurable (fun p : Path d ↦ pathCoordinates p i) :=
  (measurable_pi_apply i).comp measurable_pathCoordinates

/-- The coordinate processes generate the Borel σ-algebra of the path space. -/
private theorem eq_of_map_pathCoordinates {μ μ' : Measure (Path d)}
    (h : μ.map pathCoordinates = μ'.map pathCoordinates) : μ = μ' := by
  have hle : (inferInstance : MeasurableSpace (Path d)) ≤
      MeasurableSpace.comap pathCoordinates inferInstance := by
    change borel (Path d) ≤ _
    rw [ContinuousMap.borel_eq_iSup_comap_eval]
    apply iSup_le
    intro t
    rw [← BorelSpace.measurable_eq (α := Vec d)]
    have ht (i : Fin d) : Measurable (fun f : Fin d → ℝ≥0 → ℝ ↦ f i t) :=
      (measurable_pi_apply t).comp (measurable_pi_apply i)
    let : MeasurableSpace (Path d) := MeasurableSpace.comap pathCoordinates inferInstance
    exact (measurable_pi_iff.mpr fun i ↦ (ht i).comp (comap_measurable pathCoordinates)).comap_le
  ext s hs
  obtain ⟨S, hS, rfl⟩ := hle s hs
  simpa only [Measure.map_apply measurable_pathCoordinates hS] using
    congrArg (fun m : Measure (Fin d → ℝ≥0 → ℝ) ↦ m S) h

/-- `√2 W`, for the Wiener measure `W`, is SS's Brownian path law of diffusivity `1`. -/
theorem isWiener_iff (W : Measure (Path d)) : IsWiener W ↔
    W = (SpontaneousStochasticity.Brown.brownianPathLaw (d := d) ⟨1 / 2, by simp⟩ 0).toMeasure := by
  classical
  let σ : Set.Ioi (0 : ℝ) := ⟨1 / 2, by simp⟩
  let μ : Measure (MarkovProcess.ContinuousPath ℝ) := MarkovProcess.brownianMotion 0
  let μpi := Measure.pi (fun _ : Fin d ↦ μ)
  let F : (Fin d → MarkovProcess.ContinuousPath ℝ) → Path d :=
    SpontaneousStochasticity.Brown.brownianCoordinatePath σ
  have hF : Measurable F :=
    (SpontaneousStochasticity.Brown.brownianCoordinatePath_continuous σ).measurable
  have hrate : SpontaneousStochasticity.Brown.brownianVarianceRate σ = 1 := by
    apply NNReal.eq
    change 2 * (1 / 2 : ℝ) = 1
    norm_num
  have hcoord (i : Fin d) (p : Fin d → MarkovProcess.ContinuousPath ℝ) :
      pathCoordinates (F p) i = fun t ↦ p i t := by
    funext t
    change p i (_ * t) = _
    rw [hrate, one_mul]
  let realPath (p : MarkovProcess.ContinuousPath ℝ) : ℝ≥0 → ℝ := p
  have hcoe : Measurable realPath :=
    .of_eval MarkovProcess.ContinuousPath.measurable_coordinateProcess
  have hmarg (i : Fin d) :
      (μpi.map F).map (fun p ↦ pathCoordinates p i) = μ.map realPath := by
    rw [Measure.map_map (measurable_pathCoordinate i) hF]
    change μpi.map (fun p ↦ pathCoordinates (F p) i) = _
    simp_rw [hcoord]
    change μpi.map (realPath ∘ (fun p : Fin d → MarkovProcess.ContinuousPath ℝ ↦ p i)) = _
    rw [← Measure.map_map hcoe (measurable_pi_apply i)]
    rw [(measurePreserving_eval (μ := fun _ : Fin d ↦ μ) i).map_eq]
  have hprod :
      (μpi.map F).map pathCoordinates =
        Measure.pi (fun _ : Fin d ↦ μ.map realPath) := by
    rw [Measure.map_map measurable_pathCoordinates hF]
    change μpi.map (fun p i ↦ pathCoordinates (F p) i) = _
    simp_rw [hcoord]
    exact Measure.pi_map_pi (fun _ ↦ hcoe.aemeasurable)
  have hcanonical : IsWiener (μpi.map F) := by
    have : IsProbabilityMeasure (μpi.map F) :=
      (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
    refine ⟨inferInstance, (iIndepFun_iff_map_fun_eq_pi_map
      (fun i ↦ (measurable_pathCoordinate i).aemeasurable)).2 ?_, fun i ↦ ?_⟩
    · change (μpi.map F).map pathCoordinates = _
      simp_rw [hmarg]
      exact hprod
    · have h := MarkovProcess.isBrownianReal_brownianMotion 0
      have hB : IsPreBrownianReal (fun (t : ℝ≥0) (p : MarkovProcess.ContinuousPath ℝ) ↦ p t) μ :=
        HasIndepIncrements.isPreBrownianReal_of_hasLaw
          (by simpa only [sub_zero] using h.hasLaw_eval)
          (by
            intro n t ht
            simpa only [sub_zero] using h.hasIndepIncrements n t ht)
      refine ⟨⟨fun I ↦ ?_⟩, Eventually.of_forall fun p ↦ (continuous_apply i).comp p.continuous⟩
      have hm := (Finset.measurable_restrict I).comp (measurable_pathCoordinate i)
      refine ⟨hm.aemeasurable, ?_⟩
      change (μpi.map F).map ((Finset.restrict I) ∘ (fun p ↦ pathCoordinates p i)) = _
      rw [← Measure.map_map (Finset.measurable_restrict I) (measurable_pathCoordinate i),
        hmarg, Measure.map_map (Finset.measurable_restrict I) hcoe]
      exact (hB.hasLaw I).map_eq
  change IsWiener W ↔ W = μpi.map F
  refine ⟨fun hW ↦ ?_, fun h ↦ h ▸ hcanonical⟩
  have := hW.1
  have := hcanonical.1
  apply eq_of_map_pathCoordinates
  rw [hprod]
  change W.map (fun w i ↦ pathCoordinates w i) = _
  rw [hW.2.1.map_fun_eq_pi_map fun i ↦ (measurable_pathCoordinate i).aemeasurable]
  congr 1
  funext i
  rw [← hmarg i]
  refine IsProjectiveLimit.unique (P := ProbabilityTheory.BrownianReal.projectiveFamily) ?_ ?_
  · intro I
    rw [Measure.map_map (Finset.measurable_restrict I) (measurable_pathCoordinate i)]
    exact ((hW.2.2 i).hasLaw I).map_eq
  · intro I
    rw [Measure.map_map (Finset.measurable_restrict I) (measurable_pathCoordinate i)]
    exact ((hcanonical.2.2 i).hasLaw I).map_eq

end Bridge

end
end IntermittencyChallenge
end
