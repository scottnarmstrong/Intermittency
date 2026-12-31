module

public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.AlmostMonotone
public import AnomalousScaling.Frozen.Defs.residueScale
public import AnomalousScaling.Frozen.Defs.obsGrand
public import AnomalousScaling.Frozen.Defs.condSlope
public import AnomalousScaling.Frozen.Defs.farSigma
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.LocalStability.Collar.Insert
public import AnomalousScaling.LocalStability.Defs.Slope
public import AnomalousScaling.Frozen.Defs.blockFresh
import AnomalousScaling.LocalStability.Stability.Goal
import AnomalousScaling.Root.Defs.Expansion
import Algsuperdiff.Section3.Provider.Stream.OriginConcentration
import AnomalousScaling.LocalStability.Stability.Conditional

/-!
# Local stability

AZ Theorem `t.stability` (3.17), proof at `sections/12-local-stability.tex:474-488`, with the
step "`(e.loc.goal)` implies the theorem" (`:69-72`), in the pressure range of *The multifractal
structure*, Section 6.1.

The `𝒢_i`-measurable variable is a version of the modified mean `X̃_i = E[Σ̃_i | 𝓕_{≤L'}]`
(`l.loc.meas`), so that `X_i - X̃_i = E[Σ_i - Σ̃_i | 𝓕_{≤L'}]`. The weight `1 + w` is
`𝓕_{≤L'}`-measurable, the operator norm is at most the sum of the entries, and `(e.loc.goal)`
at the coordinate vectors bounds each entry.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.LocalStability

/-- **AZ, Lemma 14.10**, in the pressure range, including order one: for a family `𝒲 t` of classes
of weights of mean one with the moment bounds at the children at the choice `P` of the parameters of
Section 8, `E[(1 + w) ‖X_i - X̃_i‖] ≤ C p γ` for every pair `i` and every weight `w` of the class
`𝒲 t` at `(I, z', L')`. Here `X` is a `𝒢_i`-measurable version of the matrix `X̃_i` of Definition
`d.loc.patch` (`modifiedMean`); it does not depend on the weight.

The index `t` has the role of `C₁`. As in the source, only `C` and `γ₀` depend on it; `J₁` and `c₀`
do not. The choice `P` is any one of the filter `choices` with the span `N_* = j + 3J + 3` of the
source, so one choice serves for this lemma and the other ones of Section 14
(`exists_common_choice`). Differences from the source: the hypothesis `𝓗₂(b - 1)` is not needed, and
the weight need not have the bounds at the root. -/
theorem local_stability_of_weight
    (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∀ᶠ P in choices d cstar κ (j + 3 * J + 3), ∀ (Λ : Type*) (𝒲 : Λ → WeightClass d κ),
      ChildMomentsAt 𝒲 cstar P →
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ t : Λ, ∃ C : ℝ, 1 ≤ C ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ p : ℝ, (γ, p) ∈ pressureRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
      L = residueScale n (blockLength κ M.gamma) r (b - 1) →
      L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
    ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m),
    Integrable (coarseSlope M hs i) M.P.toMeasure.completion ∧
    ∃ X : (ℤ → ShellField d) → Mat d, Measurable[farSigma M i] X ∧
      Integrable X M.P.toMeasure.completion ∧
      (∃ (hlo : ∃ c > 0, ∀ l, c ≤ sigmaBar M l) (hhi : ∃ B, ∀ l ≤ L' + 1, sigmaBar M l ≤ B)
        (h₁ : cube (latticePt n i.1.2) L' ⊆ cube (latticePt n i.1.1) L)
        (h₂ : cube (latticePt n i.1.1) L ⊆ cube (0 : Vec d) m),
        modifiedMean M hlo hhi h₁ h₂ (blockFresh M hs i) =ᵐ[M.P.toMeasure.completion] X) ∧
    ∀ w ∈ 𝒲 t M p n r (b - 1 - j) i.1.2,
      Measurable[sigmaLE M L' (closure (cube (latticePt n i.1.2) L'))] w →
      ∫⁻ ω, w ω ∂M.P.toMeasure = 1 →
      ∫⁻ ω, (1 + w ω) * ENNReal.ofReal (Book.Ch02.matrixOperatorNorm (condSlope M hs i ω - X ω))
          ∂M.P.toMeasure.completion ≤ ENNReal.ofReal (C * p * γ) := by
  refine ⟨6, fun J j J₀ hJ hj hJ₀ ↦ ?_⟩
  have hjκ : 8 < (j : ℝ) * κ := by
    have h14 : (14 : ℝ) ≤ j := by exact_mod_cast (show 14 ≤ j by omega)
    nlinarith only [h14, hκ.1]
  filter_upwards [exists_loc_goal_of_weight d j hd hcstar hκ hjκ
    (show j + 2 ≤ j + 3 * J + 3 by omega)] with P H Λ 𝒲 h𝒲
  obtain ⟨c₀, hc₀, hc₀1, H⟩ := H Λ 𝒲 h𝒲
  refine ⟨c₀, hc₀, hc₀1, fun t ↦ ?_⟩
  obtain ⟨C, hC, H⟩ := H t
  have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ d by omega))
  refine ⟨(d : ℝ) ^ 2 * C, one_le_mul_of_one_le_of_one_le hd2 hC, fun c hc hcc ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, hγ₀1, H⟩ := H c hc hcc
  refine ⟨γ₀, hγ₀, hγ₀1, ?_⟩
  intro γ p hrange M hM hR n r b hb m L L' hm hL hL' hs i
  have hb' : ((b - 1 - j : ℕ) : ℤ) = (b : ℤ) - 1 - j := by omega
  obtain ⟨hlo, hhi, h₁, h₂, hgoal⟩ := H γ p hrange M hM hR n r (b - 1 - j) (by omega)
    L' L m (by rw [hL', hb']) (by rw [hL, hL']; unfold residueScale; ring)
    (by rw [hm, hL]; unfold residueScale; ring) hs i
  obtain ⟨hCi, hSi, hXt, ⟨X, hXm, hXae⟩, hid⟩ := loc_meas M hM hs i hlo hhi h₁ h₂
  refine ⟨hCi, X, hXm, hXt.congr hXae, ⟨hlo, hhi, h₁, h₂, hXae⟩, fun w hw hwm hw1 ↦ ?_⟩
  replace hgoal := hgoal w hw hwm hw1
  -- from `(e.loc.goal)`
  set v : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ 1 + w ω with hv
  have hℬ : sigmaLE M L' Set.univ ≤ Root.completedSigma M := Root.sigmaLE_le_completedSigma M _ _
  have hvm : Measurable[sigmaLE M L' Set.univ] v := by
    refine measurable_const.add (hwm.mono ?_ le_rfl)
    exact sup_le_sup_right (iSup₂_mono fun _ _ ↦ biSup_mono fun _ _ ↦ Set.mem_univ _) _
  set G : (ℤ → ShellField d) → Mat d := fun ω ↦ coarseSlope M hs i ω -
    modifiedSlope M.nu_pos hlo hhi h₁ h₂ (blockFresh M hs i ω) ω with hG
  have hGi : Integrable G (Root.completedLaw M) := hCi.sub hSi
  let E (a c : Fin d) : Mat d →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ a c)
  set g : Fin d → Fin d → (ℤ → ShellField d) → ℝ := fun a c ω ↦ G ω a c with hg
  have hgi (a c : Fin d) : Integrable (g a c) (Root.completedLaw M) := (E a c).integrable_comp hGi
  set f : Fin d → Fin d → (ℤ → ShellField d) → ℝ := fun a c ↦
    condExp (sigmaLE M L' Set.univ) (Root.completedLaw M) (g a c) with hf
  have hfm (a c : Fin d) :
      Measurable[Root.completedSigma M] fun ω ↦ v ω * ENNReal.ofReal |f a c ω| :=
    (hvm.mono hℬ le_rfl).mul
      (continuous_abs.measurable.comp
        ((stronglyMeasurable_condExp.mono hℬ).measurable)).ennreal_ofReal
  have hdiff : ∀ᵐ ω ∂Root.completedLaw M, ∀ a c, (condSlope M hs i ω - X ω) a c = f a c ω := by
    have h1 : ∀ᵐ ω ∂Root.completedLaw M, condSlope M hs i ω - X ω =
        condExp (sigmaLE M L' Set.univ) (Root.completedLaw M) G ω := by
      have hX' : modifiedMean M hlo hhi h₁ h₂ (blockFresh M hs i) =ᵐ[Root.completedLaw M] X := hXae
      have hid' : (fun ω ↦ condSlope M hs i ω -
          modifiedMean M hlo hhi h₁ h₂ (blockFresh M hs i) ω) =ᵐ[Root.completedLaw M]
          condExp (sigmaLE M L' Set.univ) (Root.completedLaw M) G := hid
      filter_upwards [hX', hid'] with ω hω hω'
      rw [← hω, hω']
    have h2 : ∀ᵐ ω ∂Root.completedLaw M, ∀ a c,
        condExp (sigmaLE M L' Set.univ) (Root.completedLaw M) G ω a c = f a c ω :=
      ae_all_iff.2 fun a ↦ ae_all_iff.2 fun c ↦ (E a c).comp_condExp_comm hGi
    filter_upwards [h1, h2] with ω hω hω' a c
    rw [hω, hω']
  have hentry (a c : Fin d) :
      ∫⁻ ω, v ω * ENNReal.ofReal |f a c ω| ∂Root.completedLaw M ≤
        ENNReal.ofReal (C * p * γ) := by
    have hunit (k : Fin d) : Book.Ch02.vecNorm (Pi.single k 1 : Vec d) = 1 := by
      simp [Book.Ch02.vecNorm]
    have h := hgoal (Pi.single a 1) (Pi.single c 1) (hunit a) (hunit c)
    rw [hM.1] at h
    refine (stability_lintegral_mul_abs_condExp_le hℬ hvm (hgi a c)).trans
      (le_of_eq_of_le (lintegral_congr fun ω ↦ ?_) h)
    have hac : vecDot (Pi.single a 1) (matVecMul (G ω) (Pi.single c 1)) = g a c ω := by
      simp [hg, vecDot, matVecMul, Pi.single_apply]
    rw [← hac]
  change ∫⁻ ω, v ω * ENNReal.ofReal (Book.Ch02.matrixOperatorNorm (condSlope M hs i ω - X ω))
      ∂Root.completedLaw M ≤ _
  have hpt : ∀ᵐ ω ∂Root.completedLaw M, v ω *
      ENNReal.ofReal (Book.Ch02.matrixOperatorNorm (condSlope M hs i ω - X ω)) ≤
      ∑ a, ∑ c, v ω * ENNReal.ofReal |f a c ω| := by
    filter_upwards [hdiff] with ω hω
    simp only [← Finset.mul_sum]
    refine mul_le_mul_right ?_ _
    refine (ENNReal.ofReal_le_ofReal
      (Provider.Stream.matrixOperatorNorm_le_sum_univ_abs_entry _)).trans_eq ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by rw [hω]
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_finsetSum _ fun a _ ↦ Finset.measurable_sum _ fun c _ ↦ hfm a c]
  refine (Finset.sum_le_sum fun a _ ↦ (lintegral_finsetSum _ fun c _ ↦ hfm a c).le.trans
    (Finset.sum_le_sum fun c _ ↦ hentry a c)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show (d : ℝ) ^ 2 * C * p * γ = (d : ℝ) ^ 2 * (C * p * γ) by ring,
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ 2),
    ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast, sq]
  exact (mul_assoc _ _ _).symm

/-- AZ Theorem 3.17 in the pressure range, including order one. -/
theorem local_stability_of_one_le
    (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ p : ℝ, (γ, p) ∈ pressureRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), Book.Ch02.vecNorm e = 1 → Book.Ch02.vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
      AlmostMonotone M n e e' p κ r 2 (b - 1) →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
      L = residueScale n (blockLength κ M.gamma) r (b - 1) →
      L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
    ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m),
    Integrable (coarseSlope M hs i) M.P.toMeasure.completion ∧
    ∃ X : (ℤ → ShellField d) → Mat d, Measurable[farSigma M i] X ∧
      Integrable X M.P.toMeasure.completion ∧
      ∫⁻ ω, (structureFunction M n e e' p L' + ENNReal.ofReal (cellAvg (pairCells d n L' i.1)
          fun y ↦ Book.Ch02.vecNorm (obsGrand M hs e' y ω) ^ p)) *
        ENNReal.ofReal (Book.Ch02.matrixOperatorNorm (condSlope M hs i ω - X ω))
          ∂M.P.toMeasure.completion ≤
        ENNReal.ofReal (C * p * γ) * structureFunction M n e e' p L' := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨J₁, H⟩ := local_stability_of_weight d hd cstar hcstar κ hκ
  refine ⟨J₁, fun J j J₀ hJ hj hJ₀ ↦ ?_⟩
  obtain ⟨c₀, hc₀, hc₀1, H⟩ := (cellWeights_childMoments hd hcstar hκ).exists_of_eventually hd
    hcstar.1 (Nat.le_add_left 1 _) ((H J j J₀ hJ hj hJ₀).mono fun _ H ↦ H Unit _)
  obtain ⟨C, hC, H⟩ := H ()
  refine ⟨C, c₀, hC, hc₀, hc₀1, fun c hc hcc ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, hγ₀1, H⟩ := H c hc hcc
  refine ⟨γ₀, hγ₀, hγ₀1, ?_⟩
  intro γ p hr M hM hR n e e' he he' r b hb hmono m L L' hm hL hL' hs i
  obtain ⟨hCi, X, hXm, hXi, -, H⟩ := H γ p hr M hM hR n r b hb m L L' hm hL hL' hs i
  exact ⟨hCi, X, hXm, hXi, lintegral_add_cellAvg_mul_le hcstar ⟨hr.1, hr.2.1.trans hγ₀1⟩ M hM hR he
    he' hr.2.2.1 (hJ₀ ▸ hb) hmono hL' hs i H⟩

end AnomalousScaling.LocalStability
