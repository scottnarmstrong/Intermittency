module

public import IntermittentField.Inviscid.Balance.Flux.Limit
public import IntermittentField.Inviscid.Balance.Lp.Diff
import IntermittentField.Inviscid.Balance.Viscous
import IntermittentField.Inviscid.Balance.Event.Duality
import IntermittentField.Inviscid.Negative.Reg.Carrier

/-!
# The local energy at two viscosities (Lemma 7.3, (e.inv.viscous) and (e.inv.error))

`sections/07-inviscid.tex:196-211`. At every `ν`, `∫_D χ ν|∇u^ν|² = -ν ∫∇u^ν·(u^ν∇χ) - ⟨𝟙_D J^ν ξ, 𝐤_0ᵗ(u^ν∇χ)⟩`
(`ivbal_energy_eq`). The pairing is `Σ_i ∫ G^ν_i (𝐤_0ᵗψ)_i` (`ivbal_pair_eq_gen`); with `ivbal_diff_bounds` and the
multiplier bound the difference of the pairings at `ν` and `μ` is at most `d(t · d m c_F + a_ν · d m (Δ + √d t))`
(`ivbal_energy_diff`), `t = ivbalT`, in terms of a bound `c_F` in `H^{s₀}` of an extension of `u^μ|_D`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology SpontaneousStochasticity
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} [NeZero d]

local notation "D" => cube (0 : Vec d) 0

/-- **`(e.inv.viscous)` at every `ν`** (07:196-199). -/
theorem ivbal_energy_eq (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (ξ : Vec d) {χ : Vec d → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ D) :
    ∫ x in D, χ x * ν.1 * vecNormSq (ivbalGrad ν ω ξ x) =
      -(ν.1 * ∫ x in D, vecDot (ivbalGrad ν ω ξ x)
        (fun i ↦ ivlim_sol 0 ξ ω ν x * fderiv ℝ χ x (basisVec i))) -
      ∫ x in D, vecDot (matVecMul (coeffField 0 0 ω x) (ivbalGrad ν ω ξ x))
        (fun i ↦ ivlim_sol 0 ξ ω ν x * fderiv ℝ χ x (basisVec i)) := by
  have hDm := (cube_isDomain (0 : Vec d) 0).1.measurableSet
  obtain ⟨U, W, hsol, hfn, hgrad, hfU, hgae⟩ := ivneg_affine_solution ν ω ξ
  have h := ivbal_viscous ν.1 ω U hsol hχ hc hs
  have hae : ∀ᵐ x ∂volume.restrict D, U.grad x = ivbalGrad ν ω ξ x ∧ U.toFun x = ivlim_sol 0 ξ ω ν x := by
    filter_upwards [hgae, hfU] with x h1 h2
    exact ⟨h1, h2⟩
  have hcongr (F G : Vec d → ℝ) (hFG : ∀ x, U.grad x = ivbalGrad ν ω ξ x →
      U.toFun x = ivlim_sol 0 ξ ω ν x → F x = G x) : ∫ x in D, F x = ∫ x in D, G x := by
    refine setIntegral_congr_ae hDm ?_
    filter_upwards [(ae_restrict_iff' hDm).1 hae] with x hx hxD
    exact hFG x (hx hxD).1 (hx hxD).2
  have e1 := hcongr (fun x ↦ χ x * ν.1 * vecNormSq (U.grad x))
    (fun x ↦ χ x * ν.1 * vecNormSq (ivbalGrad ν ω ξ x)) fun x h1 _ ↦ by rw [h1]
  have e2 := hcongr (fun x ↦ vecDot (U.grad x) (fun i ↦ U.toFun x * fderiv ℝ χ x (basisVec i)))
    (fun x ↦ vecDot (ivbalGrad ν ω ξ x) (fun i ↦ ivlim_sol 0 ξ ω ν x * fderiv ℝ χ x (basisVec i)))
    fun x h1 h2 ↦ by rw [h1, h2]
  have e3 := hcongr (fun x ↦ vecDot (matVecMul (coeffField 0 0 ω x) (U.grad x))
      (fun i ↦ U.toFun x * fderiv ℝ χ x (basisVec i)))
    (fun x ↦ vecDot (matVecMul (coeffField 0 0 ω x) (ivbalGrad ν ω ξ x))
      (fun i ↦ ivlim_sol 0 ξ ω ν x * fderiv ℝ χ x (basisVec i))) fun x h1 h2 ↦ by rw [h1, h2]
  rw [← e1, h, e2, e3]
  ring

/-- `ivbalPair` at `n = 0` for `σ₀ = ν` is the pairing at `ν`, as a sum of `H^{-s₀}`–`H^{s₀}` pairings. -/
theorem ivbal_pair_eq_gen (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (ξ : Vec d) (φ : Vec d → Vec d)
    (hG : ∀ i, MemLp (Set.indicator D fun x ↦ ivbalGrad ν ω ξ x i) 2 volume)
    (hg : ∀ i, MemLp (ivbalDual ω φ i) 2 volume) :
    ∫ x in D, vecDot (matVecMul (coeffField 0 0 ω x) (ivbalGrad ν ω ξ x)) (φ x) =
      ∑ i, ∫ x, Set.indicator D (fun x ↦ ivbalGrad ν ω ξ x i) x * ivbalDual ω φ i x := by
  have e : ivbalNu ν 0 = ν := Subtype.ext (by simp [ivbalNu])
  have := ivbal_pair_eq ν ω ξ 0 φ (fun i ↦ by simpa [ivbalG, e] using hG i) hg
  simpa [ivbalPair, ivbalG, e] using this

/-- The multiplier property of `∂_jχ 𝐤_0^{ji}` on `H^{s₀}` with constant `m` (SS (10.35), `ivbal_mult`). -/
@[expose] def ivbalMultOK (M : ABKModel d) (χ : Vec d → ℝ) (m : ℝ) (ω : ℤ → ShellField d) : Prop :=
  0 ≤ m ∧ ∀ (i j : Fin d) (f : Vec d → ℝ) (B : ℝ), HasSobolevNormLE (3 * M.gamma / 4) f B →
    HasSobolevNormLE (3 * M.gamma / 4) (fun x ↦ fderiv ℝ χ x (basisVec j) * coeffField 0 0 ω x j i * f x) (m * B)


omit [NeZero d] in
/-- The field `𝐤_0ᵗ (g ∇χ)` is in `H^{s₀}` if `g` agrees on `D` with an `H^{s₀}(ℝ^d)` function `f`. -/
theorem ivbal_dual_smul (M : ABKModel d) {ω : ℤ → ShellField d} {χ : Vec d → ℝ} {m : ℝ}
    (hm : ivbalMultOK M χ m ω) (hs : tsupport χ ⊆ D) {g f : Vec d → ℝ} {B : ℝ}
    (hg : HasSobolevNormLE (3 * M.gamma / 4) f B) (hfg : ∀ᵐ x ∂volume.restrict D, f x = g x) (i : Fin d) :
    HasSobolevNormLE (3 * M.gamma / 4)
      (ivbalDual ω (fun x j ↦ g x * fderiv ℝ χ x (basisVec j)) i) (d * (m * B)) := by
  have hζ0 j x (hx : x ∉ D) : fderiv ℝ χ x (basisVec j) = 0 := by
    have : fderiv ℝ χ x = 0 := Function.notMem_support.1 fun h ↦ hx (hs (support_fderiv_subset ℝ h))
    simp [this]
  have hsum := ivflux_hasSobolevNormLE_sum Finset.univ fun j _ ↦ hm.2 i j _ B hg
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hDm := (cube_isDomain (0 : Vec d) 0).1.measurableSet
  refine ivflux_hasSobolevNormLE_congr hsum ?_
  filter_upwards [(ae_restrict_iff' hDm).1 hfg] with x hx
  by_cases hxD : x ∈ D
  · simp only [ivbalDual, matVecMul, matTranspose, Matrix.transpose_apply, hx hxD]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  · simp [ivbalDual, matVecMul, hζ0 _ x hxD]

/-- **The local energy at two viscosities** (07:196-211, (e.inv.viscous) and (e.inv.error)): with `ψ^κ = u^κ ∇χ`,
`|E_ν - E_μ| ≤ |ν ∫∇u^ν·ψ^ν| + |μ ∫∇u^μ·ψ^μ| + d (t · d m c_F + a_ν · d m (Δ + √d t))`, where `E_κ = ∫_D χ κ |∇u^κ|²`,
`m` is a multiplier constant, `c_F` bounds in `H^{s₀}` any `f` equal to `u^μ` a.e. on `D` (the paper's `ζ u^ν`; `∂_jχ`
is supported in `D`), `t = ivbalT`, `Δ = ivbalDiff` and `a_ν = C₀ ρ_ν |ξ| + |ξ| C₂` bounds `𝟙_D ∂_i u^ν` in `H^{-s₀}`. -/
theorem ivbal_energy_diff (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32) :
    ∃ C0 C1 C2 : ℝ, 0 ≤ C0 ∧ 0 ≤ C1 ∧ 0 ≤ C2 ∧ ∀ (ω : ℤ → ShellField d) (ξ : Vec d) {χ : Vec d → ℝ}
      (_ : ContDiff ℝ (⊤ : ℕ∞) χ) (_ : HasCompactSupport χ) (_ : tsupport χ ⊆ D) {m : ℝ}
      (_ : ivbalMultOK M χ m ω) (ν μ : {v : ℝ // 0 < v}) (_ : ivcoarse_K M (ivbalExp M) ν ω ≠ ⊤)
      (_ : ivcoarse_K M (ivbalExp M) μ ω ≠ ⊤) {cF : ℝ}
      (f : Vec d → ℝ) (_ : HasSobolevNormLE (3 * M.gamma / 4) f cF)
      (_ : ∀ᵐ x ∂volume.restrict D, f x = ivlim_sol 0 ξ ω μ x),
      |(∫ x in D, χ x * ν.1 * vecNormSq (ivbalGrad ν ω ξ x)) -
          ∫ x in D, χ x * μ.1 * vecNormSq (ivbalGrad μ ω ξ x)| ≤
        |ν.1 * ∫ x in D, vecDot (ivbalGrad ν ω ξ x)
            (fun i ↦ ivlim_sol 0 ξ ω ν x * fderiv ℝ χ x (basisVec i))| +
          |μ.1 * ∫ x in D, vecDot (ivbalGrad μ ω ξ x)
            (fun i ↦ ivlim_sol 0 ξ ω μ x * fderiv ℝ χ x (basisVec i))| +
          d * (ivbalT M C1 ν μ ω ξ * (d * (m * cF)) +
            (C0 * (ivbalRoot M (ivbalExp M) ν ω * vecNorm ξ) + vecNorm ξ * C2) *
              (d * (m * ((ivbalDiff ν μ ω ξ).toReal + Real.sqrt d * ivbalT M C1 ν μ ω ξ)))) := by
  obtain ⟨C0, C1, C2, hC0, hC1, hC2, hb⟩ := ivbal_diff_bounds M ⟨hγ.1, by linarith [hγ.2]⟩
  refine ⟨C0, C1, C2, hC0, hC1, hC2, fun ω ξ χ hχ hc hs m hm ν μ hKν hKμ cF f hF hfu ↦ ?_⟩
  obtain ⟨hdiff, hlift, hGν⟩ := hb ν μ ω ξ hKν hKμ
  obtain ⟨-, -, hGμ⟩ := hb μ ν ω ξ hKμ hKν
  set ψν : Vec d → Vec d := fun x i ↦ ivlim_sol 0 ξ ω ν x * fderiv ℝ χ x (basisVec i) with hψν
  set ψμ : Vec d → Vec d := fun x i ↦ ivlim_sol 0 ξ ω μ x * fderiv ℝ χ x (basisVec i) with hψμ
  set ψΔ : Vec d → Vec d := fun x i ↦ (ivlim_sol 0 ξ ω ν x - ivlim_sol 0 ξ ω μ x) * fderiv ℝ χ x (basisVec i)
    with hψΔ
  have hdual i x : ivbalDual ω ψν i x = ivbalDual ω ψμ i x + ivbalDual ω ψΔ i x := by
    simp only [ivbalDual, matVecMul, hψν, hψμ, hψΔ, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hdμ i := ivbal_dual_smul M hm hs hF hfu i
  have hdΔ i := ivbal_dual_smul M hm hs (g := fun x ↦ ivlim_sol 0 ξ ω ν x - ivlim_sol 0 ξ ω μ x)
    (ivflux_hasSobolevNormLE_mono (by linarith [hγ.2]) hlift)
    (ae_restrict_of_forall_mem (cube_isDomain (0 : Vec d) 0).1.measurableSet fun _ hx ↦ Set.indicator_of_mem hx _) i
  have hmΔ i : MemLp (ivbalDual ω ψΔ i) 2 volume := ivflux_memLp (hdΔ i)
  have hmμ i : MemLp (ivbalDual ω ψμ i) 2 volume := ivflux_memLp (hdμ i)
  have hmν i : MemLp (ivbalDual ω ψν i) 2 volume := by
    rw [show ivbalDual ω ψν i = fun x ↦ ivbalDual ω ψμ i x + ivbalDual ω ψΔ i x from funext (hdual i)]
    exact (hmμ i).add (hmΔ i)
  have hGνm i : MemLp (Set.indicator D fun x ↦ ivbalGrad ν ω ξ x i) 2 volume := ivflux_memLp (hGν i)
  have hGμm i : MemLp (Set.indicator D fun x ↦ ivbalGrad μ ω ξ x i) 2 volume := ivflux_memLp (hGμ i)
  have hGΔ i : (Set.indicator D fun x ↦ ivbalGrad ν ω ξ x i - ivbalGrad μ ω ξ x i) =
      fun x ↦ Set.indicator D (fun x ↦ ivbalGrad ν ω ξ x i) x - Set.indicator D (fun x ↦ ivbalGrad μ ω ξ x i) x := by
    funext x
    by_cases hx : x ∈ D <;> simp [Set.indicator_of_mem, hx]
  set T1 := ivbalT M C1 ν μ ω ξ * (d * (m * cF)) with hT1
  set T2 := (C0 * (ivbalRoot M (ivbalExp M) ν ω * vecNorm ξ) + vecNorm ξ * C2) *
    (d * (m * ((ivbalDiff ν μ ω ξ).toReal + Real.sqrt d * ivbalT M C1 ν μ ω ξ))) with hT2
  have im {a b : Vec d → ℝ} (ha : MemLp a 2 volume) (hb : MemLp b 2 volume) :
      Integrable (fun x ↦ a x * b x) volume := ha.integrable_mul hb
  have hGΔm i : MemLp (Set.indicator D fun x ↦ ivbalGrad ν ω ξ x i - ivbalGrad μ ω ξ x i) 2 volume := by
    rw [hGΔ i]; exact (hGνm i).sub (hGμm i)
  have hterm i : (∫ x, Set.indicator D (fun x ↦ ivbalGrad ν ω ξ x i) x * ivbalDual ω ψν i x) -
      (∫ x, Set.indicator D (fun x ↦ ivbalGrad μ ω ξ x i) x * ivbalDual ω ψμ i x) =
      (∫ x, Set.indicator D (fun x ↦ ivbalGrad ν ω ξ x i - ivbalGrad μ ω ξ x i) x * ivbalDual ω ψμ i x) +
      ∫ x, Set.indicator D (fun x ↦ ivbalGrad ν ω ξ x i) x * ivbalDual ω ψΔ i x := by
    rw [← integral_sub (im (hGνm i) (hmν i)) (im (hGμm i) (hmμ i)),
      ← integral_add (im (hGΔm i) (hmμ i)) (im (hGνm i) (hmΔ i))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [hdual i x, congrFun (hGΔ i) x]; ring
  have hP : |(∫ x in D, vecDot (matVecMul (coeffField 0 0 ω x) (ivbalGrad ν ω ξ x))
        (fun i ↦ ivlim_sol 0 ξ ω ν x * fderiv ℝ χ x (basisVec i))) -
      ∫ x in D, vecDot (matVecMul (coeffField 0 0 ω x) (ivbalGrad μ ω ξ x))
        (fun i ↦ ivlim_sol 0 ξ ω μ x * fderiv ℝ χ x (basisVec i))| ≤
      d * (T1 + T2) := by
    have hPν : (∫ x in D, vecDot (matVecMul (coeffField 0 0 ω x) (ivbalGrad ν ω ξ x))
        (fun i ↦ ivlim_sol 0 ξ ω ν x * fderiv ℝ χ x (basisVec i))) =
        ∑ i, ∫ x, Set.indicator D (fun x ↦ ivbalGrad ν ω ξ x i) x * ivbalDual ω ψν i x :=
      ivbal_pair_eq_gen ν ω ξ ψν hGνm hmν
    have hPμ : (∫ x in D, vecDot (matVecMul (coeffField 0 0 ω x) (ivbalGrad μ ω ξ x))
        (fun i ↦ ivlim_sol 0 ξ ω μ x * fderiv ℝ χ x (basisVec i))) =
        ∑ i, ∫ x, Set.indicator D (fun x ↦ ivbalGrad μ ω ξ x i) x * ivbalDual ω ψμ i x :=
      ivbal_pair_eq_gen μ ω ξ ψμ hGμm hmμ
    rw [hPν, hPμ, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (T1 + T2) fun i _ ↦ ?_).trans_eq (by simp [mul_add])
    rw [hterm i]
    refine (abs_add_le _ _).trans (add_le_add (ivbal_dual_le (hdiff i) (hdμ i)) (ivbal_dual_le (hGν i) (hdΔ i)))
  rw [ivbal_energy_eq ν ω ξ hχ hc hs, ivbal_energy_eq μ ω ξ hχ hc hs]
  obtain ⟨h1, h2⟩ := abs_le.1 hP
  have a1 := neg_abs_le (ν.1 * ∫ x in D, vecDot (ivbalGrad ν ω ξ x)
    (fun i ↦ ivlim_sol 0 ξ ω ν x * fderiv ℝ χ x (basisVec i)))
  have a2 := le_abs_self (ν.1 * ∫ x in D, vecDot (ivbalGrad ν ω ξ x)
    (fun i ↦ ivlim_sol 0 ξ ω ν x * fderiv ℝ χ x (basisVec i)))
  have a3 := neg_abs_le (μ.1 * ∫ x in D, vecDot (ivbalGrad μ ω ξ x)
    (fun i ↦ ivlim_sol 0 ξ ω μ x * fderiv ℝ χ x (basisVec i)))
  have a4 := le_abs_self (μ.1 * ∫ x in D, vecDot (ivbalGrad μ ω ξ x)
    (fun i ↦ ivlim_sol 0 ξ ω μ x * fderiv ℝ χ x (basisVec i)))
  exact abs_le.2 ⟨by linarith, by linarith⟩

end IntermittentField
