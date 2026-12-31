module

public import IntermittentField.Inviscid.Measure.Assembly.Limit
public import IntermittentField.Inviscid.Measure.Faces
public import IntermittentField.Inviscid.Balance.Lp.Ae
public import IntermittentField.Inviscid.PreA.Moments
public import IntermittentField.Frozen.existsUnique_tendsto_sigmaBar
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
import IntermittentField.Inviscid.Measure.Assembly.Bdry
import IntermittentField.Inviscid.Balance.Rigid.Unif
import IntermittentField.Inviscid.Uniqueness.Viscous

/-!
# The energy measure `Mg` as a measurable limit (Step 3 of Theorem 3.1(d), 07:268-272)

`ivmeasA_measure`: for `γ ≤ γ_A` there is a family `Mg ω` of `Mat d`-valued vector measures, carried by `D̄`,
measurable in `ω`, positive semidefinite on Borel sets, equal to `0` off a measurable event of full
measure, and on that event the weak limit of `(ν/σ̄_0(ν)) JᵗJ dx` along the measurable indices
`i_k(ω)` at which `R²_{ν_i} + X_{ν_i} ≤ j_*(ω)` (`ivmeasB_select`). The event `liminf (R² + X) < ∞` is
`ivmeasB_liminf_ae` (`Ω₂` omits `X_ν`, see the source note at 07:202). PSD is the conjunct `PosSemidef`
(`ivmeasA_psd`).
-/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology Metric
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- The interior limit along `ν_n = 2^{-n} σ₀`: `∫ χ dq^{ν_n}_ξ → 𝓘_ξ(χ)/σ₀` from (e.inv.balance). -/
theorem ivmeasB_hint (M : ABKModel d) (σ₀ : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (ξ : Vec d)
    {χ : Vec d → ℝ} {I : ℝ}
    (hσ : Tendsto (fun n ↦ sigmaBar { M with nu := (ivbalNu σ₀ n).1, nu_pos := (ivbalNu σ₀ n).2 } 0) atTop
      (𝓝 σ₀.1))
    (hI : Tendsto (fun n ↦ ∫ x in cube (0 : Vec d) 0, χ x * (ivbalNu σ₀ n).1 *
      vecNormSq (ivbalGrad (ivbalNu σ₀ n) ω ξ x)) atTop (𝓝 I)) :
    Tendsto (fun n ↦ ∫ x, χ x ∂ivmeasB_q M (ivbalNu σ₀ n) ω ξ) atTop (𝓝 (σ₀.1⁻¹ * I)) := by
  have := (hσ.inv₀ σ₀.2.ne').mul hI
  refine this.congr fun n ↦ ?_
  rw [ivmeasB_integral_q, ← ivmeasA_cube_zero, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [ivmeasB_f, div_eq_inv_mul]
  ring

/-- **The pathwise assembly along an index sequence**: if `i_k → ∞`, `R²` is bounded and the traces satisfy
the geometric boundary bound along `ν_{i_k}`, then the polarized limits assemble into `Mg`. -/
theorem ivmeasB_pathwise (M : ABKModel d) (σ₀ : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
    (hσ : Tendsto (fun n ↦ sigmaBar { M with nu := (ivbalNu σ₀ n).1, nu_pos := (ivbalNu σ₀ n).2 } 0) atTop
      (𝓝 σ₀.1))
    (hlim : ∀ (ξ : Vec d) (χ : Vec d → ℝ), ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      tsupport χ ⊆ cube (0 : Vec d) 0 →
      Tendsto (fun n ↦ ∫ x in cube (0 : Vec d) 0, χ x * (ivbalNu σ₀ n).1 *
        vecNormSq (ivbalGrad (ivbalNu σ₀ n) ω ξ x)) atTop (𝓝 (ivbalI M.gamma σ₀ ω ξ χ)))
    {i : ℕ → ℕ} (hi : Tendsto i atTop atTop) {B A κ : ℝ} {J : ℕ} (hκ : 0 < κ)
    (hB : ∀ k, ivpre_R M (ivbalNu σ₀ (i k)) ω ^ 2 ≤ B)
    (hpath : ∀ j : ℕ, J ≤ j → ∀ k, ∀ δ : ℝ, δ ≤ (3 : ℝ) ^ (-(j : ℤ)) →
      ivmeasA_tau M (ivbalNu σ₀ (i k)) ω (ivmeasA_nbhd 0 (1 / 2) δ) ≤
        ENNReal.ofReal (A * (3 : ℝ) ^ (-κ * (j : ℝ)))) :
    ∃ Mg : VectorMeasure (Vec d) (Mat d),
      (∀ E, MeasurableSet E → Mg E = Mg (E ∩ closedBall (0 : Vec d) (1 / 2))) ∧
      (∀ E, MeasurableSet E → (Mg E).PosSemidef) ∧
      ∀ g : Vec d → ℝ, Continuous g → ∀ a b : Fin d, Tendsto (fun k ↦
        (ivbalNu σ₀ (i k)).1 / sigmaBar { M with nu := (ivbalNu σ₀ (i k)).1, nu_pos := (ivbalNu σ₀ (i k)).2 } 0 *
          ∫ x in cube 0 0, g x * ((gradMatrix (ivbalNu σ₀ (i k)).2 0 ω x).transpose *
            gradMatrix (ivbalNu σ₀ (i k)).2 0 ω x) a b) atTop (𝓝 ((∫ᵛ x, g x ∂•Mg) a b)) :=
  ivmeasB_assemble M (fun k ↦ ivbalNu σ₀ (i k)) ω hB
    (fun a b ε _ χ hχ ↦ ⟨_, (ivmeasB_hint M σ₀ ω (Pi.single a 1 + ε • Pi.single b 1) hσ
      (hlim _ χ hχ.1 hχ.2.1 (by rw [ivmeasA_cube_zero]; exact hχ.2.2))).comp hi⟩)
    (ivmeasB_bdry M _ ω hκ hpath)

omit [NeZero d] in
/-- Measurability of the entries of `Mg ω E` from measurability of the integrals of `[0,1]`-valued
continuous functions. -/
theorem ivmeasB_measurable_of_integral {Ω : Type*} [MeasurableSpace Ω]
    (Mg : Ω → VectorMeasure (Vec d) (Mat d))
    (hK : ∀ ω E, MeasurableSet E → Mg ω E = Mg ω (E ∩ closedBall (0 : Vec d) (1 / 2)))
    (h : ∀ g : Vec d → ℝ, Continuous g → (∀ x, 0 ≤ g x ∧ g x ≤ 1) → ∀ a b : Fin d,
      Measurable fun ω ↦ (∫ᵛ x, g x ∂•Mg ω) a b) {E : Set (Vec d)} (hE : MeasurableSet E) :
    Measurable fun ω ↦ Mg ω E := by
  refine measurable_pi_iff.2 fun a ↦ measurable_pi_iff.2 fun b ↦ ?_
  let L : Mat d →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) b).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ Fin d → ℝ) a)
  refine ivmeasA_measurable_apply (fun ω ↦ (Mg ω).mapRange L.toAddMonoidHom L.continuous) ?_ hE
  intro g hg hg1
  have e : (fun ω ↦ ∫ᵛ x, g x ∂•(Mg ω).mapRange L.toAddMonoidHom L.continuous) =
      fun ω ↦ (∫ᵛ x, g x ∂•Mg ω) a b :=
    funext fun ω ↦ (ivmeasA_integral_comp (isCompact_closedBall _ _) (hK ω) L hg).symm
  rw [e]
  exact h g hg hg1 a b

/-- **The energy measure (Step 3 of Theorem 3.1(d), 07:252-279)**: for `γ ≤ γ_A` there are `σ₀ = σ̄_0(0)`,
a full-measure event `G`, measurable indices `i_k(ω) ≥ k` (at which `R² + X ≤ j_*(ω)`) and a random
`Mat d`-valued measure `Mg ω` (`0` off `G`), carried by `D̄`, measurable in `ω`, positive semidefinite,
with `(ν/σ̄_0(ν)) ∫_D g JᵗJ → ∫ g dMg ω` along `ν = ν_{i_k(ω)}`, `ν_n = 2^{-n} σ₀`. -/
theorem ivmeasA_measure (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ (σ₀ : {v : ℝ // 0 < v}) (Mg : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d))
        (G : Set (ℤ → ShellField d)) (i : ℕ → (ℤ → ShellField d) → ℕ),
        Tendsto (fun ν : {v : ℝ // 0 < v} ↦ sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0)
          (comap Subtype.val (𝓝[>] 0)) (𝓝 σ₀.1) ∧
        MeasurableSet G ∧ M.P.toMeasure G = 1 ∧ (∀ k, Measurable (i k)) ∧
        (∀ ω E, MeasurableSet E → Mg ω E = Mg ω (E ∩ closedBall (0 : Vec d) (1 / 2))) ∧
        (∀ E, MeasurableSet E → Measurable fun ω ↦ Mg ω E) ∧
        (∀ ω E, MeasurableSet E → (Mg ω E).PosSemidef) ∧
        ∀ ω ∈ G, (∀ k, k ≤ i k ω) ∧ ∀ g : Vec d → ℝ, Continuous g → ∀ a b : Fin d,
          Tendsto (fun k ↦ (ivbalNu σ₀ (i k ω)).1 /
            sigmaBar { M with nu := (ivbalNu σ₀ (i k ω)).1, nu_pos := (ivbalNu σ₀ (i k ω)).2 } 0 *
            ∫ x in cube 0 0, g x * ((gradMatrix (ivbalNu σ₀ (i k ω)).2 0 ω x).transpose *
              gradMatrix (ivbalNu σ₀ (i k ω)).2 0 ω x) a b) atTop (𝓝 ((∫ᵛ x, g x ∂•Mg ω) a b)) := by
  classical
  have : NeZero d := ⟨by omega⟩
  have hc := hcstar.1
  obtain ⟨C1, Ctail, C, hC1, hCt, hC, hfp⟩ := ivmeasA_faces_pathwise d cstar hc
  obtain ⟨Ctail', hCt', hmom⟩ := ivpre_moments d cstar hc C1 hC1 11 le_rfl
  obtain ⟨γ₁, h₁, hfp⟩ := hfp (max Ctail Ctail') (le_max_left _ _)
  obtain ⟨γ₂, h₂, -, -, hmom⟩ := hmom (max Ctail Ctail') (le_max_right _ _)
  obtain ⟨γ₃, h₃, hlimae⟩ := ivbal_limit_ae d hd cstar hcstar
  obtain ⟨γ₄, h₄, hσex⟩ := existsUnique_tendsto_sigmaBar d hd cstar hcstar
  refine ⟨min (min γ₁ γ₂) (min γ₃ γ₄), lt_min (lt_min h₁ h₂) (lt_min h₃ h₄), fun γ hγ hle M hM hrot ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨l₁, l₂⟩, l₃, l₄⟩ := hle
  choose s₀ hs₀ using fun m ↦ (hσex γ hγ l₄ M hM hrot m).exists
  set σ₀ : {v : ℝ // 0 < v} := ⟨s₀ 0, (hs₀ 0).1⟩ with hσ₀
  have hσ : Tendsto (fun n ↦ sigmaBar { M with nu := (ivbalNu σ₀ n).1, nu_pos := (ivbalNu σ₀ n).2 } 0)
      atTop (𝓝 σ₀.1) := (hs₀ 0).2.comp (ivbal_nu_tendsto σ₀)
  obtain ⟨hα, hq⟩ := hmom γ hγ l₂
  obtain ⟨B, Cm, hBtop, hCm, hBmom⟩ := hq 2
  set α := ivpre_alpha (max Ctail Ctail') γ with hαdef
  have hP := ivbridge_shellLaw M hM hc
  have hRm (n) := ivpre_measurable_R M (ivbalNu σ₀ n)
  have hXm (n) : Measurable fun ω ↦ (ivpre_X M hP (ivbalNu σ₀ n) C1 α 11 ω : ℝ) :=
    (measurable_from_top (f := fun m : ℕ ↦ (m : ℝ))).comp (ivpre_measurable_X M hP (ivbalNu σ₀ n) C1 α 11)
  have ha (n) : Measurable fun ω ↦ ivpre_R M (ivbalNu σ₀ n) ω ^ 2 +
      (ivpre_X M hP (ivbalNu σ₀ n) C1 α 11 ω : ℝ) := ((hRm n).pow_const 2).add (hXm n)
  have hsum (n) := (show _ ∧ _ from hBmom M hM hrot (ivbalNu σ₀ n)).1
  have hfr := ivmeasB_liminf_ae (P := M.P.toMeasure) (fun n ω ↦ ivpre_R M (ivbalNu σ₀ n) ω)
    (fun n ω ↦ (ivpre_X M hP (ivbalNu σ₀ n) C1 α 11 ω : ℝ)) hRm hXm
    (fun n ω ↦ zero_le_one.trans (ivpre_one_le_R M _ ω)) (c := 4 * (1 - α)) (by linarith [hα.2]) hBtop.ne
    (fun n ↦ (le_self_add.trans le_self_add).trans (hsum n))
    (fun n ↦ (le_add_self.trans le_self_add).trans (hsum n))
  have hfaces := ae_all_iff.2 fun n ↦ ((hfp γ hγ l₁).2 M hM (ivbalNu σ₀ n))
  have hlim := hlimae γ hγ l₃ M hM hrot s₀ (fun m ↦ (hs₀ m).2) σ₀ rfl
  have hall : ∀ᵐ ω ∂M.P.toMeasure, (∃ j : ℕ, ∃ᶠ n in atTop,
        ivpre_R M (ivbalNu σ₀ n) ω ^ 2 + (ivpre_X M hP (ivbalNu σ₀ n) C1 α 11 ω : ℝ) ≤ j) ∧
      (∀ n, ∀ j : ℕ, ivpre_X M hP (ivbalNu σ₀ n) C1 α 11 ω ≤ j → ∀ (c : Vec d) (r : ℝ), 0 < r →
        ∀ δ : ℝ, δ ≤ (3 : ℝ) ^ (-(j : ℤ)) → ivmeasA_tau M (ivbalNu σ₀ n) ω (ivmeasA_nbhd c r δ) ≤
          ENNReal.ofReal (C * (1 + ivpre_R M (ivbalNu σ₀ n) ω ^ 2) *
            (3 : ℝ) ^ (-(2 * α - 1) * (j : ℝ)))) ∧
      (∀ (ξ : Vec d) (χ : Vec d → ℝ), ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
        tsupport χ ⊆ cube (0 : Vec d) 0 →
        Tendsto (fun n ↦ ∫ x in cube (0 : Vec d) 0, χ x * (ivbalNu σ₀ n).1 *
          vecNormSq (ivbalGrad (ivbalNu σ₀ n) ω ξ x)) atTop (𝓝 (ivbalI M.gamma σ₀ ω ξ χ))) := by
    filter_upwards [hfr, hfaces, hlim] with ω h1 h2 h3 using ⟨h1, h2, h3⟩
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hall)
  have hGm : MeasurableSet Nᶜ := hNm.compl
  have hG (ω) (hω : ω ∈ Nᶜ) := not_not.1 (Set.compl_subset_compl.2 hNsub hω)
  obtain ⟨i, b, hi, hib⟩ := ivmeasB_select _ ha hGm (fun ω hω ↦ (hG ω hω).1)
  have key : ∀ ω ∈ Nᶜ, ∃ Mg : VectorMeasure (Vec d) (Mat d),
      (∀ E, MeasurableSet E → Mg E = Mg (E ∩ closedBall (0 : Vec d) (1 / 2))) ∧
      (∀ E, MeasurableSet E → (Mg E).PosSemidef) ∧
      ∀ g : Vec d → ℝ, Continuous g → ∀ a b : Fin d, Tendsto (fun k ↦
        (ivbalNu σ₀ (i k ω)).1 / sigmaBar
          { M with nu := (ivbalNu σ₀ (i k ω)).1, nu_pos := (ivbalNu σ₀ (i k ω)).2 } 0 * ∫ x in cube 0 0, g x *
          ((gradMatrix (ivbalNu σ₀ (i k ω)).2 0 ω x).transpose * gradMatrix (ivbalNu σ₀ (i k ω)).2 0 ω x) a b)
        atTop (𝓝 ((∫ᵛ x, g x ∂•Mg) a b)) := by
    intro ω hω
    obtain ⟨-, h2, h3⟩ := hG ω hω
    have hRX (k) := (hib ω hω k).2
    have hX0 (k) : (0 : ℝ) ≤ (ivpre_X M hP (ivbalNu σ₀ (i k ω)) C1 α 11 ω : ℝ) := Nat.cast_nonneg _
    have hR2 (k) : ivpre_R M (ivbalNu σ₀ (i k ω)) ω ^ 2 ≤ b ω := by linarith [hRX k, hX0 k]
    have hXb (k) : ivpre_X M hP (ivbalNu σ₀ (i k ω)) C1 α 11 ω ≤ b ω :=
      (Nat.cast_le (α := ℝ)).1 (by linarith [hRX k, sq_nonneg (ivpre_R M (ivbalNu σ₀ (i k ω)) ω)])
    refine ivmeasB_pathwise M σ₀ ω hσ h3 (i := fun k ↦ i k ω)
      (tendsto_atTop_mono (fun k ↦ (hib ω hω k).1) tendsto_id) (A := C * (1 + b ω)) (κ := 2 * α - 1)
      (J := b ω) (by linarith [hα.1]) hR2 fun j hj k δ hδ ↦ ?_
    refine (h2 (i k ω) j ((hXb k).trans hj) 0 (1 / 2) (by norm_num) δ hδ).trans ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith [hR2 k]) hC.le) (by positivity))
  let Mg : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d) := fun ω ↦
    if h : ω ∈ Nᶜ then (key ω h).choose else 0
  have hMg (ω) (h : ω ∈ Nᶜ) : Mg ω = (key ω h).choose := by simp only [Mg, h, ↓reduceDIte]
  have hMg0 (ω) (h : ω ∉ Nᶜ) : Mg ω = 0 := by simp only [Mg, h, ↓reduceDIte]
  have hsupp : ∀ ω E, MeasurableSet E → Mg ω E = Mg ω (E ∩ closedBall (0 : Vec d) (1 / 2)) := by
    intro ω E hE
    by_cases h : ω ∈ Nᶜ
    · rw [hMg ω h]; exact (key ω h).choose_spec.1 E hE
    · rw [hMg0 ω h]; simp
  refine ⟨σ₀, Mg, Nᶜ, i, ?_, hGm, ?_, hi, hsupp, ?_, ?_, fun ω hω ↦ ⟨fun k ↦ (hib ω hω k).1, ?_⟩⟩
  · exact (hs₀ 0).2
  · exact (prob_compl_eq_one_iff hNm).2 hN0
  · refine fun E hE ↦ ivmeasB_measurable_of_integral Mg hsupp ?_ hE
    intro g hg _ a b
    let F : ℕ → (ℤ → ShellField d) → ℝ := fun n ω ↦ (ivbalNu σ₀ n).1 /
      sigmaBar { M with nu := (ivbalNu σ₀ n).1, nu_pos := (ivbalNu σ₀ n).2 } 0 *
        ∫ x in cube 0 0, g x * ((gradMatrix (ivbalNu σ₀ n).2 0 ω x).transpose *
          gradMatrix (ivbalNu σ₀ n).2 0 ω x) a b
    have hF (n) : Measurable (F n) :=
      measurable_const.mul (ivuniq_measurable_energyIntegral (ivbalNu σ₀ n).2 0 hg a b)
    have hFi (k) : Measurable fun ω ↦ F (i k ω) ω :=
      (measurable_from_prod_countable_left (f := fun p : (ℤ → ShellField d) × ℕ ↦ F p.2 p.1) hF).comp
        (measurable_id.prodMk (hi k))
    refine measurable_of_tendsto_metrizable (f := fun k ω ↦ if ω ∈ Nᶜ then F (i k ω) ω else 0)
      (fun k ↦ Measurable.ite hGm (hFi k) measurable_const) (tendsto_pi_nhds.2 fun ω ↦ ?_)
    by_cases h : ω ∈ Nᶜ
    · simp only [h, ↓reduceIte]
      rw [hMg ω h]
      exact (key ω h).choose_spec.2.2 g hg a b
    · simp only [h, ↓reduceIte]
      have h0 : (∫ᵛ x, g x ∂•Mg ω) = 0 := by
        rw [hMg0 ω h]; exact VectorMeasure.integral_zero_vectorMeasure
      rw [h0]
      simp
  · intro ω E hE
    by_cases h : ω ∈ Nᶜ
    · rw [hMg ω h]; exact (key ω h).choose_spec.2.1 E hE
    · rw [hMg0 ω h]; exact Matrix.PosSemidef.zero
  · intro g hg a b
    rw [hMg ω hω]
    exact (key ω hω).choose_spec.2.2 g hg a b

end IntermittentField
