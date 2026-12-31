module

public import IntermittentField.Signed.Mollify.Fubini
public import IntermittentField.Signed.Mollify.Norm
import IntermittentField.Inviscid.Negative.Path.Sub
import IntermittentField.Signed.Mollify.Rep

/-!
# The mollified pairing converges: `⟨T, S_ε φ_ε⟩ → ⟨T, φ⟩`

`sections/07-inviscid.tex:225`: if `φ_ε → φ` in `H^s` and `T` is a bounded functional on `H^s`, then
`⟨T, S_ε φ_ε⟩ → ⟨T, φ⟩`. The value `⟨T, φ⟩` is the limit `c` of `T ψ` along test functions `ψ → φ` in `H^s` (`happ`).
The proof splits `S_ε φ_ε = S_ε(φ_ε - ψ) + S_ε ψ` and uses `‖S_ε‖ ≤ 1` (`sgmol_norm_le`) and the strong convergence
`S_ε ψ → ψ` (`sgmol_tendsto`).
-/

public section

namespace IntermittentField

open MeasureTheory Metric Filter Topology SpontaneousStochasticity Homogenization

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `T` is additive in differences of test functions. -/
theorem SgmolBounded.map_sub {s : ℝ} {O : Set E} {T : (E → ℝ) → ℝ} (hT : SgmolBounded s O T)
    {f g : E → ℝ} (hf : f ∈ SgmolTest O) (hg : g ∈ SgmolTest O) : T (f - g) = T f - T g := by
  have := hT.1 f hf g hg 1 (-1)
  simpa [sub_eq_add_neg] using this

/-- `S_ε` is additive on continuous compactly supported functions. -/
theorem sgmolS_sub (ρ : E → ℝ) {ε : ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hsupp : tsupport ρ ⊆ ball 0 1)
    (hε : 0 < ε) {f g : E → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hg : Continuous g)
    (hgc : HasCompactSupport g) : sgmolS ρ ε (f - g) = sgmolS ρ ε f - sgmolS ρ ε g := by
  have hκ := (sgmolRho_contDiff hρ ε).continuous
  have hκc := sgmolRho_hasCompactSupport hsupp hε
  funext x
  have hI : ∀ {k : E → ℝ}, Continuous k → HasCompactSupport k →
      Integrable (fun y ↦ sgmolRho ρ ε (x - y) * k y) volume := fun {k} hk hkc ↦ by
    refine (Continuous.mul (hκ.comp (continuous_const.sub continuous_id)) hk).integrable_of_hasCompactSupport ?_
    exact hkc.mul_left
  simp only [sgmolS, Pi.sub_apply, mul_sub]
  exact integral_sub (hI hf hfc) (hI hg hgc)

/-- The support of a difference lies in the union of the supports. -/
private theorem tsupport_sub_subset (f g : E → ℝ) : tsupport (f - g) ⊆ tsupport f ∪ tsupport g :=
  closure_minimal ((Function.support_sub f g).trans (Set.union_subset_union subset_closure subset_closure))
    (isClosed_closure.union isClosed_closure)

/-- **`⟨T, S_ε φ_ε⟩ → ⟨T, φ⟩`** (07:225): `φ_ε → φ` in `H^s`, `φ_ε` continuous with compact support whose
`ε`-neighbourhood lies in the open set `O`, `T` bounded on `H^s` test functions in `O`, and `c = ⟨T, φ⟩` is
approximated by `T ψ` for test functions `ψ` with `ψ → φ` in `H^s` (`happ`). -/
theorem sgmol_pairing_tendsto {ρ : E → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hnn : ∀ x, 0 ≤ ρ x)
    (hint : ∫ x, ρ x = 1) (hsupp : tsupport ρ ⊆ ball 0 1) {s : ℝ} {O : Set E} (hO : IsOpen O)
    {T : (E → ℝ) → ℝ} (hT : SgmolBounded s O T) {φ : E → ℝ} {c : ℝ} (φ' : ℝ → E → ℝ)
    (happ : ∀ δ > 0, ∃ ψ ∈ SgmolTest O,
      HasSobolevNormLE s (fun y : Vec d ↦ ψ (WithLp.toLp 2 y) - φ (WithLp.toLp 2 y)) δ ∧ |T ψ - c| ≤ δ)
    (hφ' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Continuous (φ' ε) ∧ HasCompactSupport (φ' ε) ∧
      ∀ x ∈ tsupport (φ' ε), ball x ε ⊆ O)
    (hconv : ∀ δ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      HasSobolevNormLE s (fun y : Vec d ↦ φ' ε (WithLp.toLp 2 y) - φ (WithLp.toLp 2 y)) δ) :
    Tendsto (fun ε ↦ T (sgmolS ρ ε (φ' ε))) (𝓝[>] (0 : ℝ)) (𝓝 c) := by
  obtain ⟨-, C, hC⟩ := id hT
  rw [Metric.tendsto_nhds]
  intro η hη
  set K := max C 0 with hK
  have hK0 : 0 ≤ K := le_max_right _ _
  have hδ : 0 < η / (3 * K + 2) := by positivity
  set δ := η / (3 * K + 2) with hδdef
  obtain ⟨ψ, hψ, hψφ, hTψ⟩ := happ δ hδ
  have hψJ := sgmol_hasSobolevNormLE_J s hψ.1 hψ.2.1
  obtain ⟨r, hr, hrO⟩ := hψ.2.1.isCompact.exists_thickening_subset_open hO hψ.2.2
  have e3 := sgmol_tendsto hρ hnn hint hsupp s hψJ hδ
  filter_upwards [hφ', hconv δ hδ, e3, Ioo_mem_nhdsGT hr] with ε ⟨hc1, hc2, hc3⟩ h2 h3 h4
  have hε : 0 < ε := h4.1
  have hψnb : ∀ x ∈ tsupport ψ, ball x ε ⊆ O := fun x hx ↦
    (ball_subset_thickening hx ε).trans ((thickening_mono h4.2.le _).trans hrO)
  have hSψ : sgmolS ρ ε ψ ∈ SgmolTest O := sgmolS_mem hρ hsupp hε hψ.1.continuous hψ.2.1 hψnb
  have hdc : HasCompactSupport (φ' ε - ψ) := hc2.sub hψ.2.1
  have hdO : ∀ x ∈ tsupport (φ' ε - ψ), ball x ε ⊆ O := fun x hx ↦
    (tsupport_sub_subset _ _ hx).elim (hc3 x) (hψnb x)
  have hSd : sgmolS ρ ε (φ' ε - ψ) ∈ SgmolTest O :=
    sgmolS_mem hρ hsupp hε (hc1.sub hψ.1.continuous) hdc hdO
  have hsplit : sgmolS ρ ε (φ' ε) = sgmolS ρ ε (φ' ε - ψ) + sgmolS ρ ε ψ := by
    rw [sgmolS_sub ρ hρ hsupp hε hc1 hc2 hψ.1.continuous hψ.2.1]
    abel
  have hadd : T (sgmolS ρ ε (φ' ε)) = T (sgmolS ρ ε (φ' ε - ψ)) + T (sgmolS ρ ε ψ) := by
    rw [hsplit]
    have := hT.1 _ hSd _ hSψ 1 1
    simpa using this
  have hd : HasSobolevNormLE s (fun y : Vec d ↦ (φ' ε - ψ) (WithLp.toLp 2 y)) (δ + δ) := by
    have := ivneg_hasSobolevNormLE_sub h2 hψφ
    convert this using 1
    funext y
    simp
  have hb1 := hC _ hSd _ (sgmol_norm_le hρ hnn hint hsupp s hd hε)
  have hdiff : sgmolS ρ ε ψ - ψ ∈ SgmolTest O := by
    simpa [sub_eq_add_neg] using SgmolTest.comb hSψ hψ 1 (-1)
  have hb2 := hC _ hdiff _ h3
  rw [hT.map_sub hSψ hψ] at hb2
  rw [Real.dist_eq]
  have e1 : |T (sgmolS ρ ε (φ' ε - ψ))| ≤ K * (δ + δ) :=
    hb1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have e2 : |T (sgmolS ρ ε ψ) - T ψ| ≤ K * δ :=
    hb2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ.le)
  have htot : T (sgmolS ρ ε (φ' ε)) - c =
      T (sgmolS ρ ε (φ' ε - ψ)) + (T (sgmolS ρ ε ψ) - T ψ) + (T ψ - c) := by
    rw [hadd]
    ring
  rw [htot]
  calc |T (sgmolS ρ ε (φ' ε - ψ)) + (T (sgmolS ρ ε ψ) - T ψ) + (T ψ - c)|
      ≤ |T (sgmolS ρ ε (φ' ε - ψ))| + |T (sgmolS ρ ε ψ) - T ψ| + |T ψ - c| :=
        abs_add_three _ _ _
    _ ≤ K * (δ + δ) + K * δ + δ := by linarith
    _ < η := by
      have : (3 * K + 2) * δ = η := by rw [hδdef]; field_simp
      nlinarith

end IntermittentField
