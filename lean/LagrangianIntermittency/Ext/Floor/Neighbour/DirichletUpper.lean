module

public import SpontaneousStochasticity.Resolvent.Killed.Variational
import SpontaneousStochasticity.Brown.Representative
import SpontaneousStochasticity.Localexit.PoissonBarriers
import SpontaneousStochasticity.Resolvent.MaxPrinciple

/-! # The slab upper bound for bounded nonnegative loads

The unit-cube bound in `sections/06-floor.tex:135` follows by comparing
to the torsion solution and using SS's slab comparison. -/

public section

open MeasureTheory Filter Set Homogenization
open SpontaneousStochasticity SpontaneousStochasticity.Resolvent
open DivergenceFormProcess.Form
open scoped ENNReal

namespace LagrangianIntermittency

/-- On a translated unit cube, a zero-trace Laplace solution with load
between zero and one lies between zero and one eighth almost everywhere. -/
theorem floor_unitCube_poisson_bounds {d : ℕ} (hd : 2 ≤ d) (z : Vec d)
    {f : Vec d → ℝ} (hf : ∀ x ∈ openCube z 1, f x ∈ Icc (0 : ℝ) 1)
    (w : H10Function (openCube z 1))
    (hw : IsScalarForcedWeakSolution (fun _ => (1 : Mat d)) (openCube z 1) f w.toH1Function) :
    ∀ᵐ x ∂volume.restrict (openCube z 1), w.toH1Function x ∈ Icc (0 : ℝ) (1 / 8) := by
  classical
  let : NeZero d := ⟨by omega⟩
  let U := openCube z 1
  let μ : Measure (Vec d) := volume.restrict U
  have hU := killed_openCube_domain z 1
  let : IsFiniteMeasure μ := hU.isFiniteMeasure_restrict_volume
  let f₁ : ScalarL2 U := (memLp_const (μ := μ) (1 : ℝ)).toLp (fun _ => 1)
  have hf₁ : f₁ =ᵐ[μ] fun _ => (1 : ℝ) := MemLp.coeFn_toLp _
  let σ : Set.Ioi (0 : ℝ) := ⟨1, zero_lt_one⟩
  let hEll := Brown.brownianScalar_elliptic hU.isOpen.measurableSet (sigma := 1) zero_lt_one
  obtain ⟨v, hv, hvw⟩ := killedResolventLinear_exists_lift hU zero_lt_one
    (lam := 0) le_rfl hEll f₁
  have hue : ZeroTraceSobolev.ofH10Function v = Brown.brownianDirichlet z 1 σ le_rfl f₁ := hv
  have hvOne : IsScalarForcedWeakSolution (fun _ => (1 : Mat d)) U (fun _ => 1) v.toH1Function := by
    refine ⟨(memLp_const (μ := μ) (1 : ℝ)), fun φ => ?_⟩
    simpa only [one_smul, zero_mul, sub_zero] using (hvw.2 φ).trans
      (integral_congr_ae (hf₁.mono fun x hx => by simp only [zero_mul, sub_zero, hx]))
  have hf₁top : MemLp f₁ ∞ μ := (memLp_const (1 : ℝ)).ae_eq hf₁.symm
  obtain ⟨vRep, ⟨_, hRep⟩, _⟩ :=
    Brown.existsUnique_brownianDirichletRep hd z (by norm_num : (0 : ℝ) < 1) σ
      (lam := 0) le_rfl f₁ hf₁top
  let V (x : Vec d) : ℝ := if hx : x ∈ closure U then vRep ⟨x, hx⟩ else 0
  have hV : ContinuousOn V (closure U) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : (closure U).domRestrict V = vRep := by
      funext x
      change V x = vRep x
      simp only [V, dite_eq_left x.property]
      rfl
    rw [he]
    exact vRep.continuous
  have hVa : V =ᵐ[μ] v.toH1Function.toFun := by
    rw [← hue, ZeroTraceSobolev.toL2_ofH10Function] at hRep
    filter_upwards [hRep, v.toH1Function.coeFn_toScalarL2, ae_restrict_mem hU.isOpen.measurableSet]
      with x hx hvx hxU
    have hc := subset_closure hxU
    simpa only [V, dite_eq_left hc, ← hx hc] using hvx
  have hvbd := Localexit.localexit_poisson_one_le hd v hvOne (hV.mono subset_closure) hVa
  have hcmp : ∀ᵐ x ∂μ, w.toH1Function x ≤ v.toH1Function x := by
    obtain ⟨p, hp, _⟩ := killedWeak_truncation hU (w - v) (M := 0) (by rfl)
    apply Localexit.localexit_poisson_compare hU hw hvOne (fun x hx => (hf x hx).2)
    refine ⟨p, ?_⟩
    rw [hp]
    change (fun x => max ((w.toH1Function - v.toH1Function).toFun x - 0) 0) = _
    simp only [sub_zero, H1Function.sub_toFun]
  have hpos : ∀ᵐ x ∂μ, 0 ≤ w.toH1Function x := by
    apply killedWeak_nonneg (k := fun _ => 0) (lam := 0) hU zero_lt_one le_rfl
      (by simp [matTranspose]) w ?_
      (ae_restrict_of_forall_mem hU.isOpen.measurableSet fun x hx => (hf x hx).1)
    simpa only [one_smul, add_zero, zero_mul, sub_zero] using hw
  filter_upwards [hpos, hcmp, hVa, ae_restrict_mem hU.isOpen.measurableSet]
    with x h₀ h₁ h₂ hx
  exact ⟨h₀, h₁.trans (h₂ ▸ hvbd x hx)⟩

end LagrangianIntermittency
