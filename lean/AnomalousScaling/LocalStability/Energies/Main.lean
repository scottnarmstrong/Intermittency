module

public import AnomalousScaling.Interfaces.TwoLevel
public import AnomalousScaling.Frozen.Defs.AlmostMonotone
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.LocalStability.Defs.Quantities
public import AnomalousScaling.LocalStability.Defs.Weight
public import AnomalousScaling.LocalStability.Collar.Insert
public import AnomalousScaling.TwoLevel.Defs.Solutions
public import AnomalousScaling.TwoLevel.Defs.Error
public import AnomalousScaling.Root.Defs.Shell
public import AnomalousScaling.Frozen.Defs.residueScale
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import AnomalousScaling.LocalStability.Collar.Main
import AnomalousScaling.LocalStability.Collar.NearFactors
import AnomalousScaling.LocalStability.Energies.Factors
import AnomalousScaling.LocalStability.Energies.Sum
import AnomalousScaling.LocalStability.Whitney.Geometry
import AnomalousScaling.LocalStability.Whitney.LayerVolume
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.Prelim.Shared.ShellSigma

/-!
# The weighted energies

AZ Proposition `p.loc.energies` (`sections/12-local-stability.tex:456-472`):
`E[(1 + w) 𝔐[e; w]] ≤ C (pγ)²`, `E[(1 + w) 𝔐[e; u]] ≤ C pγ` and `E[(1 + w) 𝔐^δ] ≤ C γ²`,
from Theorem `t.two.level`(a), through the collar bounds.

Each bound is stated for a measurable majorant of the energy: it gives the bound for the energy
itself by monotonicity, and the Cauchy–Schwarz inequality of the proof of Theorem `t.stability`
applies to the majorants without the measurability of `𝔐` in the sample.

The source's `b - 1 - j` is `b` here, so that `L' = m_b`, `1 ≤ b` and `𝓗_2(b)` holds; the integer
`M₀` of `p_Q = (1 + ē_Q + E_Q)^{M₀}` is arbitrary. On the near cubes the weight is integrated by
`(e.loc.insert)`; on the others, by the Cauchy–Schwarz inequality term by term and
`(e.loc.indep)`. The constants of the expansions are chosen in the proof, so that none of them
appears in the statement.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.TwoLevel AnomalousScaling.LocalStability.Whitney
open scoped ENNReal Pointwise

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

/-- For a far cube `Q`, `p_Q` and `e_Q` are `𝓕_{≤L'}(81Q) ∨ 𝓕_{>L'}`-measurable (`12:415`), so
that `(e.loc.indep)` applies to them. -/
private theorem energies_measurable_far [NeZero d] (M : ABKModel d) (Q : TriadicCube d)
    (L' : ℤ) {L : ℤ} (hQ : Q.scale + 4 ≤ L) (m : ℤ) (M₀ : ℕ) :
    let ebar := fun ω ↦ patchBarError (fun x k ↦ TwoLevel.cubeError M (1 / 16) x k L ω) Q
    let E := fun ω : ℤ → ShellField d ↦ patchSmoothSize M.gamma (fun k ↦
      (shellSize M.gamma k (cube (cubeCenter Q) (Q.scale + 3)) (ω k)).toReal) Q.scale m
    let σ := sigmaLE M L' (closure (cube (cubeCenter Q) (Q.scale + 4))) ⊔
      completion M.P.toMeasure (shellsSigma d (Set.Ioi L'))
    Measurable[σ] (fun ω ↦ ENNReal.ofReal (patchFactor M₀ (ebar ω) (E ω))) ∧
      Measurable[σ] fun ω ↦ ENNReal.ofReal (patchError M₀ (ebar ω) (E ω)) := by
  intro ebar E σ
  have hgood : MeasurableSet[σ] {ω : ℤ → ShellField d | Cutoff.LowerTailGood ω} := by
    refine (le_sup_left (α := MeasurableSpace (ℤ → ShellField d))) _ (MeasurableSet.of_compl
      (le_sup_right (α := MeasurableSpace (ℤ → ShellField d)) _
        (MeasurableSpace.measurableSet_generateFrom ?_)))
    exact ae_iff.1 (Cutoff.ae_lowerTailGood M)
  have hshell : ∀ k : ℤ, ∀ y ∈ closure (cube (cubeCenter Q) (Q.scale + 4)), ∀ a b,
      Measurable[σ] fun ω : ℤ → ShellField d ↦ ω k y a b := fun k y hy a b ↦ by
    have h : Measurable[σ] fun ω : ℤ → ShellField d ↦ ω k y := by
      refine Measurable.of_comap_le ?_
      rcases le_or_gt k L' with hk | hk
      · refine le_trans ?_ (le_sup_left : _ ≤ σ)
        refine le_trans ?_ (le_sup_left (α := MeasurableSpace (ℤ → ShellField d)))
        exact le_trans (le_iSup₂ (f := fun x (_ : x ∈ closure (cube (cubeCenter Q)
            (Q.scale + 4))) ↦ MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k x)
              inferInstance) y hy)
          (le_iSup₂ (f := fun k (_ : k ≤ L') ↦ ⨆ x ∈ closure (cube (cubeCenter Q)
            (Q.scale + 4)), MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k x)
              inferInstance) k hk)
      · refine le_trans ?_ (le_sup_right : _ ≤ σ)
        refine le_trans ?_ (le_sup_left (α := MeasurableSpace (ℤ → ShellField d)))
        refine le_trans ?_ (comap_le_shellsSigma (S := Set.Ioi L') hk)
        rw [show (fun ω : ℤ → ShellField d ↦ ω k y) = (fun j : ShellField d ↦ j y) ∘ (· k)
            from rfl, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (ShellField.measurable_eval y).comap_le
    exact (measurable_pi_apply b).comp ((measurable_pi_apply a).comp h)
  obtain ⟨he, hE⟩ := measurable_locEnergies_factors M (mΩ := σ) Q hQ m hgood hshell
  have hF : Measurable[σ] fun ω ↦ patchFactor M₀ (ebar ω) (E ω) :=
    ((measurable_const.add he).add hE).pow_const _
  exact ⟨hF.ennreal_ofReal, (hF.mul (he.add hE)).ennreal_ofReal⟩

/-- A far cube is at distance at least `√d 3^{L'}` from the grandchild, with its closure. -/
private theorem energies_far_dist {Q : TriadicCube d} {W : Set (Vec d)} {L : ℤ}
    (h : ¬ Whitney.IsNear W L Q) :
    ∀ x ∈ closure (cube (cubeCenter Q) (Q.scale + 4)), ∀ y ∈ W,
      Real.sqrt d * (3 : ℝ) ^ L ≤ vecNorm (x - y) := by
  intro x hx y hy
  have hclosed : IsClosed {x : Vec d | Real.sqrt d * (3 : ℝ) ^ L ≤ vecNorm (x - y)} :=
    isClosed_le continuous_const (by
      unfold vecNorm
      fun_prop)
  refine closure_minimal (fun x hx ↦ ?_) hclosed hx
  rw [← dilatedCube_zpow_eq_cube] at hx
  change Real.sqrt d * (3 : ℝ) ^ L ≤ vecNorm (x - y)
  refine not_lt.1 fun hlt ↦ h ⟨x, ?_, y, hy, ?_⟩
  · exact (show (3 : ℝ) ^ (4 : ℤ) = 81 by norm_num) ▸ hx
  · rwa [dist_eq_norm]

/-- **AZ Proposition `p.loc.energies`** (`12:456-458`), from Theorem `t.two.level`(a), for a family
of classes of weights of mean one with the moment bounds at the children at the choice `P` of the
parameters, with `c₀` independent of the class. Every choice of the filter will do, for roots of any
span `N_* ≥ j + 2`:
`𝔐[e; w]`, `𝔐[e; u]` and `𝔐^δ` have measurable majorants `G_w`, `G_u`, `G_δ` with
`E[(1 + w) G_w] ≤ C (pγ)²`, `E[(1 + w) G_u] ≤ C pγ` and `E[(1 + w) G_δ] ≤ C γ²`. -/
theorem exists_loc_energies_of_weight (d : ℕ) [NeZero d]
    (hd : 2 ≤ d) (cstar κ : ℝ) (hcstar : cstar ∈ Set.Ioc 0 (3 / 2))
    (hκ : κ ∈ Set.Ioo (2 / 3) 1) (j M₀ : ℕ) (hj : 8 < (j : ℝ) * κ) {Nstar : ℕ}
    (hNstar : j + 2 ≤ Nstar) :
    ∀ᶠ P in choices d cstar κ Nstar, ∀ (Λ : Type*) (𝒲 : Λ → WeightClass d κ),
      ChildMomentsAt 𝒲 cstar P →
    ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ t : Λ, ∃ C : ℝ, 1 ≤ C ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ pressureRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), 1 ≤ b →
    ∀ (L' L m : ℤ), L' = residueScale n (blockLength κ M.gamma) r b →
      L - L' = j * blockLength κ M.gamma → m - L = blockLength κ M.gamma →
    ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m) (ξ : Vec d),
      vecNorm ξ = 1 →
      let W' := cube (latticePt n i.1.2) L'
    ∀ w ∈ 𝒲 t M p n r b i.1.2, Measurable[sigmaLE M L' (closure W')] w →
      ∫⁻ ω, w ω ∂M.P.toMeasure = 1 →
      let ebar := fun ω (Q : TriadicCube d) ↦
        patchBarError (fun x k ↦ TwoLevel.cubeError M (1 / 16) x k L ω) Q
      let E := fun (ω : ℤ → ShellField d) (Q : TriadicCube d) ↦ patchSmoothSize γ (fun k ↦
        (shellSize γ k (cube (cubeCenter Q) (Q.scale + 3)) (ω k)).toReal) Q.scale m
      let eQ := fun ω Q ↦ patchError M₀ (ebar ω Q) (E ω Q)
      ∃ Gw Gu Gδ : (ℤ → ShellField d) → ℝ≥0∞,
        AEMeasurable Gw M.P.toMeasure ∧ AEMeasurable Gu M.P.toMeasure ∧
        AEMeasurable Gδ M.P.toMeasure ∧
        (∀ᵐ ω ∂M.P.toMeasure,
          whitneySum W' L' (eQ ω) (twoW M hs i ω ξ) ≤ Gw ω ∧
          whitneySum W' L' (eQ ω) (twoU M n m ω ξ) ≤ Gu ω ∧
          whitneyForcingSum (sigmaBar M) W' L' (fun Q ↦ patchFactor M₀ (ebar ω Q) (E ω Q))
            (twoG M n L m i.1.1 ω ξ) ≤ Gδ ω) ∧
        (∫⁻ ω, (1 + w ω) * Gw ω ∂M.P.toMeasure) ≤ ENNReal.ofReal (C * (p * γ) ^ 2) ∧
        (∫⁻ ω, (1 + w ω) * Gu ω ∂M.P.toMeasure) ≤ ENNReal.ofReal (C * (p * γ)) ∧
        (∫⁻ ω, (1 + w ω) * Gδ ω ∂M.P.toMeasure) ≤ ENNReal.ofReal (C * γ ^ 2) := by
  have hκ0 : 0 < κ := lt_trans (by norm_num) hκ.1
  have hj8 : 8 < j := by
    have h : (j : ℝ) * κ ≤ j := mul_le_of_le_one_right (Nat.cast_nonneg _) hκ.2.le
    exact_mod_cast hj.trans_le h
  refine ⟨1, ⟨one_pos, le_rfl⟩, fun cT hcT ε₀ δcnt CX hε hδ hCX hreg s₀ hs₀0 hs₀' ↦ ?_⟩
  have hNpos : (0 : ℝ) < Nstar := Nat.cast_pos.2 (by omega)
  have hs₀ : s₀ ∈ Set.Ioc (0 : ℝ) (1 / 32) := ⟨hs₀0, (hs₀'.trans_le (min_le_left _ _)).le⟩
  obtain ⟨Ec, HC⟩ := exists_loc_collar_of_regularity d hd cstar κ hcstar hκ hε hδ hCX hreg CX le_rfl
    1 le_rfl cT hcT j j Nstar _ s₀ (by omega) le_rfl hNstar (by positivity) le_rfl hs₀0 hs₀'
  refine ⟨Ec, 8 * (M₀ + 1), fun Estar N D hE hN1 hN2 hD ↦ ?_⟩
  obtain ⟨Cfr, hCfr, HI⟩ :=
    exists_loc_insert_of_weight hd hcstar hκ hcT hε hδ hCX Nstar 32 hs₀ Estar N D
  obtain ⟨Ct₀, hCt₀, HC⟩ := HC Estar N D hE hN1 hN2 ((Nat.le_add_right _ _).trans hD)
  refine ⟨max Cfr Ct₀, hCfr.trans (le_max_left _ _), fun Ct hCt Λ 𝒲 h𝒲 ↦ ?_⟩
  have hCt1 : 1 ≤ Ct := hCfr.trans ((le_max_left _ _).trans hCt)
  obtain ⟨ci, hci, HI⟩ := HI Ct ((le_max_left _ _).trans hCt) Λ 𝒲 h𝒲
  obtain ⟨Cc, cc, hCc, hcc, HC⟩ := HC Ct ((le_max_right _ _).trans hCt)
  obtain ⟨Cn, cn, hCn, hcn, HN⟩ :=
    exists_loc_nearfactors_of_one_le d hd cstar κ hcstar hκ s₀ hs₀ cT hcT
    Nstar (by omega) Ct hCt1 M₀
  obtain ⟨Cm, γm, hCm, hγm, HM⟩ := exists_locEnergies_factor_moments d hcstar.1 M₀
  obtain ⟨S, hS, HS⟩ := exists_locEnergies_whitney_sum_le d
  obtain ⟨_, HE⟩ := whitney_partition_e d
  refine ⟨min ci (min cc cn), ⟨lt_min hci.1 (lt_min hcc.1 hcn.1), (min_le_left _ _).trans hci.2⟩,
    fun t ↦ ?_⟩
  obtain ⟨Ci, hCi, HI⟩ := HI t
  have hCi0 : 0 ≤ Ci := zero_le_one.trans hCi
  have hCm0 : 0 ≤ Cm := zero_le_one.trans hCm
  have hCc0 : 0 ≤ Cc := zero_le_one.trans hCc
  set K : ℝ := Ci * Cn ^ 2 + √(Ci * (2 * Cm)) with hK
  have hK0 : 0 ≤ K := by positivity
  set A : ℝ := S * Cc ^ 2 * K with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨max 1 (729 * A), le_max_left _ _, fun c hc ↦ ?_⟩
  have hci' : c ∈ Set.Ioc (0 : ℝ) ci := ⟨hc.1, hc.2.trans (min_le_left _ _)⟩
  have hcc' : c ∈ Set.Ioc (0 : ℝ) cc :=
    ⟨hc.1, hc.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hcn' : c ∈ Set.Ioc (0 : ℝ) cn :=
    ⟨hc.1, hc.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨γi, hγi, HI⟩ := HI c hci'
  obtain ⟨γc, hγc, HC⟩ := HC c hcc'
  obtain ⟨γn, hγn, HN⟩ := HN c hcn'
  set γ₀ : ℝ := min (min γi γc) (min γn γm) with hγ₀
  have hγ₀0 : 0 < γ₀ := lt_min (lt_min hγi.1 hγc.1) (lt_min hγn.1 hγm)
  have hγ₀i : γ₀ ≤ γi := (min_le_left _ _).trans (min_le_left _ _)
  refine ⟨γ₀, ⟨hγ₀0, hγ₀i.trans hγi.2⟩, ?_⟩
  intro γ p hr M hM hR n r b hb L' L m hL'def hLL hmL hs i ξ hξ W' w hwm hwσ hw1 ebar E eQ
  have hγM : M.gamma = γ := hM.1
  subst hγM
  have hrange : ∀ γ₁, γ₀ ≤ γ₁ → (M.gamma, p) ∈ pressureRange κ c γ₁ := fun γ₁ h₁ ↦
    ⟨hr.1, hr.2.1.trans h₁, hr.2.2⟩
  have hγ0 : 0 < M.gamma := hr.1
  have hγ256 : M.gamma ≤ 1 / 256 := hr.2.1.trans (hγ₀i.trans hγi.2)
  have hγ1 : M.gamma ≤ 1 := hγ256.trans (by norm_num)
  have hp : 1 ≤ p := hr.2.2.1
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  -- the block length
  let h : ℕ := (blockLength κ M.gamma).toNat
  have hlogγ : Real.logb 3 M.gamma < 0 :=
    Real.logb_neg (by norm_num) hγ0 (hγ256.trans_lt (by norm_num))
  have hblock : 0 < blockLength κ M.gamma := by
    unfold blockLength
    exact Int.ceil_pos.2 (mul_pos hκ0 (abs_pos.2 hlogγ.ne))
  have hhZ : (h : ℤ) = blockLength κ M.gamma := Int.toNat_of_nonneg hblock.le
  have hh1 : 1 ≤ h := by omega
  have hL'h : L' = residueScale n h r b :=
    hL'def.trans (congrArg (fun x ↦ residueScale n x r b) hhZ.symm)
  rw [← hhZ] at hLL hmL
  have hpγ : p * M.gamma ≤ 1 := by
    have h1 : p ≤ M.gamma ^ (-(1 / 2) : ℝ) := by
      have h2 : (blockLength κ M.gamma : ℝ) = (h : ℝ) := by exact_mod_cast hhZ.symm
      refine hr.2.2.2.trans ?_
      rw [h2]
      refine (mul_le_of_le_one_left (Real.rpow_nonneg (mul_nonneg hγ0.le (Nat.cast_nonneg _)) _)
        (hci'.2.trans hci.2)).trans ?_
      exact Real.rpow_le_rpow_of_nonpos hγ0
        (le_mul_of_one_le_right hγ0.le (by exact_mod_cast hh1)) (by norm_num)
    refine (mul_le_mul_of_nonneg_right h1 hγ0.le).trans ?_
    nth_rewrite 2 [← Real.rpow_one M.gamma]
    rw [← Real.rpow_add hγ0]
    exact Real.rpow_le_one hγ0.le hγ1 (by norm_num)
  have hpγ0 : 0 ≤ p * M.gamma := mul_nonneg hp0.le hγ0.le
  -- the scales
  have hr' : (0 : ℤ) ≤ (r : ℕ) := Int.natCast_nonneg _
  have hbh : (h : ℤ) ≤ (b : ℤ) * h :=
    le_mul_of_one_le_left (Int.natCast_nonneg _) (by exact_mod_cast hb)
  have hjh : (h : ℤ) ≤ (j : ℤ) * h :=
    le_mul_of_one_le_left (Int.natCast_nonneg _) (by exact_mod_cast (by omega : 1 ≤ j))
  have h3jh : (3 : ℤ) ≤ (j : ℤ) * h :=
    (show (3 : ℤ) ≤ (j : ℤ) by omega).trans
      (le_mul_of_one_le_right (Int.natCast_nonneg _) (by exact_mod_cast hh1))
  have hnL : n + 2 + h ≤ L' := by
    rw [hL'h, residueScale]
    omega
  have hz : ∀ k, (3 : ℤ) ^ (L' - 2 - n).toNat ∣ i.1.2 k := fun k ↦ by
    have h1 := dvd_trans (pow_dvd_pow (3 : ℤ)
      (show (L' - 2 - n).toNat ≤ (L - 2 - n).toNat by omega)) (i.2.1.1 k)
    have h2 := i.2.2.1 k
    rw [Pi.sub_apply] at h2
    exact (dvd_sub_left h1).1 h2
  set V := rootWindow n L' i.1.2 hs.1 hz with hV
  set T : Finset ℤ := (Finset.range (b + 1)).image fun a : ℕ ↦ residueScale n h r a with hTdef
  have hTa : ∀ a : ℕ, a ≤ b → residueScale n h r a ∈ T := fun a ha ↦
    Finset.mem_image.2 ⟨a, Finset.mem_range.2 (by omega), rfl⟩
  have hT : IsMarkedScales h T := fun s hsT t htT hst ↦ by
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hsT
    obtain ⟨a', -, rfl⟩ := Finset.mem_image.1 htT
    have h1 : (a : ℤ) - a' ≠ 0 := fun h0 ↦ hst (by rw [sub_eq_zero.1 h0])
    have h2 : residueScale n h r a - residueScale n h r a' = ((a : ℤ) - a') * h := by
      simp only [residueScale]
      ring
    rw [h2, abs_mul, Nat.abs_cast]
    exact le_mul_of_one_le_left (Int.natCast_nonneg _) (Int.one_le_abs h1)
  have hL'T : L' ∈ T := hL'h ▸ hTa b le_rfl
  have hvT : L' - h ∈ T := by
    have h1 : L' - h = residueScale n h r (b - 1 : ℕ) := by
      rw [hL'h, residueScale, residueScale, Nat.cast_sub hb]
      push_cast
      ring
    exact h1 ▸ hTa (b - 1) (Nat.sub_le _ _)
  -- `Exp y`: expansions at the root `(v, L')`, `v` the child `y` of `V`
  let Exp : (Fin d → ℤ) → ℕ → ℕ → ℝ≥0∞ → ((ℤ → ShellField d) → ℝ≥0∞) → ℝ≥0∞ → Prop :=
    fun y deg rate q Z B ↦ HasLocExpansion (completedLaw M)
      (outsideSigma M (Weighted.childWindow h V y))
      (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T (Weighted.childWindow h V y) L')
      (rootError M.nu M.gamma (sigmaBar M) (Weighted.childWindow h V y) L' s₀
        (rStar cT cstar M.gamma h)) CX (radiusProfile Ct p M.gamma (rStar cT cstar M.gamma h))
      deg rate q Z B
  -- the weight
  have hw : AEMeasurable w M.P.toMeasure :=
    NullMeasurable.aemeasurable (hwσ.mono (sigmaLE_le_completedSigma M _ _) le_rfl)
  have hρ : AEMeasurable (fun ω ↦ 1 + w ω) M.P.toMeasure := aemeasurable_const.add hw
  -- the collar bounds
  obtain ⟨Rw, Ru, Dc, hRw, hRu, hDc, hae, hexp⟩ :=
    HC M.gamma p (hrange γc ((min_le_left _ _).trans (min_le_right _ _))) M hM hR n L' L m hnL
      hLL hmL hs i hz T hT hL'T hvT
  -- the factors on the cubes
  set P : TriadicCube d → (ℤ → ShellField d) → ℝ≥0∞ :=
    fun Q ω ↦ ENNReal.ofReal (patchFactor M₀ (ebar ω Q) (E ω Q)) with hP
  set X : TriadicCube d → (ℤ → ShellField d) → ℝ≥0∞ :=
    fun Q ω ↦ ENNReal.ofReal (eQ ω Q) with hX
  have hscaleQ : ∀ Q ∈ whitneyCubes W' L', Q.scale + 4 ≤ L := fun Q hQ ↦ by
    have h1 := whitney_scale_le hQ
    omega
  have hmeas : ∀ Q ∈ whitneyCubes W' L', Measurable (P Q) ∧ Measurable (X Q) := fun Q hQ ↦ by
    obtain ⟨h1, h2⟩ := measurable_locEnergies_factors M Q (hscaleQ Q hQ) m
      (Cutoff.measurableSet_lowerTailGoodSet d) fun k y _ a a' ↦
        (measurable_pi_apply a').comp ((measurable_pi_apply a).comp
          ((ShellField.measurable_eval y).comp (measurable_pi_apply k)))
    have h3 : Measurable fun ω ↦ patchFactor M₀ (ebar ω Q) (E ω Q) :=
      ((measurable_const.add h1).add h2).pow_const _
    exact ⟨h3.ennreal_ofReal, (h3.mul (h1.add h2)).ennreal_ofReal⟩
  -- `E[(1 + w) R² X_Q²]`: insertion on the near cubes, independence on the others
  have hterm : ∀ (R : (ℤ → ShellField d) → ℝ≥0∞) (BR : ℝ), 0 ≤ BR →
      AEMeasurable R M.P.toMeasure →
      (∀ y ∈ cellIndex d 0 h,
        Exp y (4 * N + D / 16) 3 (ENNReal.ofReal (2 ^ 10 * p)) R (ENNReal.ofReal BR)) →
      ∀ (Y : TriadicCube d → (ℤ → ShellField d) → ℝ≥0∞) (degX : ℕ) (BX MX : ℝ),
        degX ≤ 3 * (M₀ + 1) → 0 ≤ BX → 0 ≤ MX →
        (∀ Q ∈ whitneyCubes W' L', Measurable (Y Q)) →
        (∀ Q ∈ whitneyCubes W' L', L' - 2 ≤ Q.scale → ∀ y ∈ cellIndex d 0 h,
          Exp y degX 0 (ENNReal.ofReal (2 ^ 10 * p)) (Y Q) (ENNReal.ofReal BX)) →
        (∀ Q ∈ whitneyCubes W' L', ∫⁻ ω, Y Q ω ^ 4 ∂M.P.toMeasure ≤ ENNReal.ofReal MX) →
        (∀ Q ∈ whitneyCubes W' L',
          Measurable[sigmaLE M L' (closure (cube (cubeCenter Q) (Q.scale + 4))) ⊔
            completion M.P.toMeasure (shellsSigma d (Set.Ioi L'))] (Y Q)) →
        ∀ Q ∈ whitneyCubes W' L',
          ∫⁻ ω, (1 + w ω) * (R ω ^ 2 * Y Q ω ^ 2) ∂M.P.toMeasure ≤
            ENNReal.ofReal (BR ^ 2 * (Ci * BX ^ 2 + √(Ci * (2 * MX)))) := by
    intro R BR hBR hRm hRexp Y degX BX MX hdeg hBX hMX hYm hYexp hYmom hYfar Q hQ
    have hdeg4 : 4 * (4 * N + D / 16) ≤ D - 3 * N := by omega
    have hdeg22 : 2 * (4 * N + D / 16) + 2 * degX ≤ D - 3 * N := by omega
    have hprod := fun y (hy : y ∈ cellIndex d 0 h) ↦
      HasLocExpansion.locEnergies_products_of_one_le (X := Y Q) (BX := ENNReal.ofReal BX)
        (outsideSigma_le_completedSigma M _) hp (hRexp y hy) hdeg4 hdeg22
    -- `(e.loc.insert)`
    have hins : ∀ (Z : (ℤ → ShellField d) → ℝ≥0∞) (Θ : ℝ), 0 ≤ Θ →
        AEMeasurable Z M.P.toMeasure →
        (∀ y ∈ cellIndex d 0 h,
          Exp y (D - 3 * N) 32 (ENNReal.ofReal (8 * p)) Z (ENNReal.ofReal Θ)) →
        ∫⁻ ω, (1 + w ω) * Z ω ∂M.P.toMeasure ≤ ENNReal.ofReal (Ci * Θ) :=
      HI M.gamma p (hrange γi hγ₀i) M hM hR n r b hb i.1.2 L' hL'def hs.1 hz w hwm
        hwσ hw1 T hT hTa
    by_cases hnear : Whitney.IsNear W' L' Q
    · have hQl : L' - 2 ≤ Q.scale := by
        have hcube : W' = translateSet (latticePt n i.1.2) (openCubeSet (originCube d L')) := by
          ext y
          rw [mem_translateSet_iff_sub_mem]
          change y ∈ cube (latticePt n i.1.2) L' ↔ _
          rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
        exact (HE (latticePt n i.1.2) L').1 Q (hcube ▸ hQ) (hcube ▸ hnear)
      have h1 := hins (fun ω ↦ R ω ^ 2 * Y Q ω ^ 2) (BR ^ 2 * BX ^ 2) (by positivity)
        ((hRm.pow_const 2).mul ((hYm Q hQ).aemeasurable.pow_const 2)) fun y hy ↦ by
          have h2 := (hprod y hy).2 (hYexp Q hQ hQl y hy)
          rwa [← ENNReal.ofReal_pow hBR, ← ENNReal.ofReal_pow hBX,
            ← ENNReal.ofReal_mul (pow_nonneg hBR _)] at h2
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      have h2 := mul_nonneg (sq_nonneg BR) (Real.sqrt_nonneg (Ci * (2 * MX)))
      linarith only [h2]
    · have h4 := hins (fun ω ↦ R ω ^ 4) (BR ^ 4) (by positivity) (hRm.pow_const 4)
        fun y hy ↦ by
          have h2 := (hprod y hy).1
          rwa [← ENNReal.ofReal_pow hBR] at h2
      have hfar : ∫⁻ ω, (1 + w ω) * Y Q ω ^ 4 ∂M.P.toMeasure ≤ ENNReal.ofReal (2 * MX) := by
        have h1 := lintegral_one_add_weight_mul M hM hwσ hw1 (Ξ := closure (cube (cubeCenter Q) (Q.scale + 4)))
          isClosed_closure.measurableSet
          (fun x hx y hy ↦ energies_far_dist hnear x hx y hy)
          (Y := fun ω ↦ Y Q ω ^ 4) ((hYfar Q hQ).pow_const 4)
        rw [h1, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
        exact mul_le_mul' le_rfl (hYmom Q hQ)
      refine (lintegral_locEnergies_cauchy_schwarz hρ hRm (hYm Q hQ).aemeasurable h4 hfar).trans
        ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ← ENNReal.ofReal_mul (by positivity), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
        ← Real.sqrt_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h5 : Ci * BR ^ 4 * (2 * MX) = (BR ^ 2) ^ 2 * (Ci * (2 * MX)) := by ring
      rw [h5, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _), mul_add]
      exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (mul_nonneg hCi0 (sq_nonneg _)))
  -- the sum over the Whitney cubes
  set a : whitneyCubes W' L' → ℝ≥0∞ := fun Q ↦ ENNReal.ofReal (cubeVolume Q.1 /
    (volume W').toReal * (3 : ℝ) ^ (((L' - Q.1.scale : ℤ) : ℝ) / 8)) with ha
  have hasum : ∑' Q, a Q ≤ ENNReal.ofReal S := HS (latticePt n i.1.2) L'
  have hsum : ∀ (R : (ℤ → ShellField d) → ℝ≥0∞) (Y : TriadicCube d → (ℤ → ShellField d) → ℝ≥0∞)
      (T₀ : ℝ), AEMeasurable R M.P.toMeasure → (∀ Q ∈ whitneyCubes W' L', Measurable (Y Q)) →
      (∀ Q ∈ whitneyCubes W' L',
        ∫⁻ ω, (1 + w ω) * (R ω ^ 2 * Y Q ω ^ 2) ∂M.P.toMeasure ≤ ENNReal.ofReal T₀) →
      AEMeasurable (fun ω ↦ ∑' Q : whitneyCubes W' L', a Q * (R ω ^ 2 * Y Q.1 ω ^ 2))
          M.P.toMeasure ∧
        ∫⁻ ω, (1 + w ω) * ∑' Q : whitneyCubes W' L', a Q * (R ω ^ 2 * Y Q.1 ω ^ 2)
            ∂M.P.toMeasure ≤ ENNReal.ofReal (S * T₀) := by
    intro R Y T₀ hRm hYm hbound
    have hm : ∀ Q : whitneyCubes W' L', AEMeasurable
        (fun ω ↦ R ω ^ 2 * Y Q.1 ω ^ 2) M.P.toMeasure := fun Q ↦
      (hRm.pow_const 2).mul ((hYm Q.1 Q.2).aemeasurable.pow_const 2)
    refine ⟨AEMeasurable.tsum fun Q ↦ (hm Q).const_mul (a Q), ?_⟩
    have hm' : ∀ Q : whitneyCubes W' L', AEMeasurable
        (fun ω ↦ (1 + w ω) * (R ω ^ 2 * Y Q.1 ω ^ 2)) M.P.toMeasure := fun Q ↦ hρ.mul (hm Q)
    have hswap : ∀ ω, (1 + w ω) * ∑' Q : whitneyCubes W' L', a Q * (R ω ^ 2 * Y Q.1 ω ^ 2) =
        ∑' Q : whitneyCubes W' L', a Q * ((1 + w ω) * (R ω ^ 2 * Y Q.1 ω ^ 2)) := fun ω ↦ by
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun Q ↦ mul_left_comm _ _ _
    rw [lintegral_congr hswap, lintegral_tsum fun Q ↦ (hm' Q).const_mul (a Q),
      ENNReal.ofReal_mul hS]
    refine le_trans (ENNReal.tsum_le_tsum (g := fun Q ↦ a Q * ENNReal.ofReal T₀) fun Q ↦ ?_) ?_
    · rw [lintegral_const_mul'' (a Q) (hm' Q)]
      exact mul_le_mul' le_rfl (hbound Q.1 Q.2)
    · rw [ENNReal.tsum_mul_right]
      exact mul_le_mul' hasum le_rfl
  have hvol : ∀ Q : TriadicCube d, 0 ≤ cubeVolume Q / (volume W').toReal := fun Q ↦
    div_nonneg (cubeVolume_pos Q).le ENNReal.toReal_nonneg
  -- the near factors
  have hnearf : ∀ Q ∈ whitneyCubes W' L', L' - 2 ≤ Q.scale → ∀ y ∈ cellIndex d 0 h, _ :=
    fun Q hQ hQl y _ ↦
      HN M.gamma p (hrange γn ((min_le_right _ _).trans (min_le_left _ _))) M hM hR L' L m
        (by change L' + (h : ℤ) ≤ L; omega) (Weighted.childWindow h V y) rfl rfl T hT hvT CX δcnt
        ε₀ Q hQl (whitney_scale_le hQ)
  have hmom := fun Q (hQ : Q ∈ whitneyCubes W' L') ↦
    HM M.gamma M hM hR (hr.2.1.trans ((min_le_right _ _).trans (min_le_right _ _))) Q L m
      (hscaleQ Q hQ)
  have hfarm := fun Q (hQ : Q ∈ whitneyCubes W' L') ↦
    energies_measurable_far M Q L' (hscaleQ Q hQ) m M₀
  set σp : ℝ := √(p * M.gamma) with hσp
  have hσ0 : 0 ≤ σp := Real.sqrt_nonneg _
  have hσ2 : σp ^ 2 = p * M.gamma := Real.sq_sqrt hpγ0
  have hCn0 : 0 ≤ Cn := zero_le_one.trans hCn
  have hebar : ∀ ω Q, 0 ≤ ebar ω Q := fun ω Q ↦
    add_nonneg (homogErrorS_nonneg (by norm_num) _ _ _ _ _)
      (homogErrorS_nonneg (by norm_num) _ _ _ _ _)
  have hE0 : ∀ ω Q, 0 ≤ E ω Q := fun ω Q ↦
    add_nonneg (mul_nonneg hγ0.le (sq_nonneg _)) (mul_nonneg (Real.sqrt_nonneg _)
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (Real.rpow_nonneg zero_le_three _)
        ENNReal.toReal_nonneg))
  have hfac : ∀ ω Q, 0 ≤ patchFactor M₀ (ebar ω Q) (E ω Q) := fun ω Q ↦
    pow_nonneg (add_nonneg (add_nonneg zero_le_one (hebar ω Q)) (hE0 ω Q)) _
  -- the energies
  have henergy : ∀ (R : (ℤ → ShellField d) → ℝ≥0∞) (F : (ℤ → ShellField d) → Vec d → ℝ)
      (BR : ℝ), 0 ≤ BR → AEMeasurable R M.P.toMeasure →
      (∀ y ∈ cellIndex d 0 h,
        Exp y (4 * N + D / 16) 3 (ENNReal.ofReal (2 ^ 10 * p)) R (ENNReal.ofReal BR)) →
      (∀ᵐ ω ∂M.P.toMeasure, ∀ Q ∈ whitneyCubes W' L',
        ENNReal.ofReal (cubeOscillation (cube (cubeCenter Q) (Q.scale + 4)) (Q.scale + 4) (F ω)) ≤
          R ω * ENNReal.ofReal (3 ^ (((L' - Q.scale : ℤ) : ℝ) / 16))) →
      ∃ G : (ℤ → ShellField d) → ℝ≥0∞, AEMeasurable G M.P.toMeasure ∧
        (∀ᵐ ω ∂M.P.toMeasure, whitneySum W' L' (eQ ω) (F ω) ≤ G ω) ∧
        ∫⁻ ω, (1 + w ω) * G ω ∂M.P.toMeasure ≤
          ENNReal.ofReal (A * (BR / Cc) ^ 2 * (p * M.gamma)) := by
    intro R F BR hBR hRm hRexp hF
    have hX2 := hterm R BR hBR hRm hRexp X (3 * (M₀ + 1)) (Cn * σp) (Cm * M.gamma ^ 2) le_rfl
      (mul_nonneg hCn0 hσ0) (mul_nonneg hCm0 (sq_nonneg _)) (fun Q hQ ↦ (hmeas Q hQ).2)
      (fun Q hQ hQl y hy ↦ (hnearf Q hQ hQl y hy).2) (fun Q hQ ↦ (hmom Q hQ).2)
      (fun Q hQ ↦ (hfarm Q hQ).2)
    obtain ⟨hGm, hGint⟩ := hsum R X _ hRm (fun Q hQ ↦ (hmeas Q hQ).2) hX2
    refine ⟨_, hGm, ?_, hGint.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    · filter_upwards [hF] with ω hω
      rw [whitneySum]
      refine ENNReal.tsum_le_tsum fun Q ↦ ?_
      set M₁ := cubeOscillation (cube (cubeCenter Q.1) (Q.1.scale + 4)) (Q.1.scale + 4) (F ω)
      have hM₁ : 0 ≤ M₁ := mul_nonneg (zpow_nonneg zero_le_three _) (Real.sqrt_nonneg _)
      have hg : ENNReal.ofReal (3 ^ (((L' - Q.1.scale : ℤ) : ℝ) / 16)) ^ 2 =
          ENNReal.ofReal (3 ^ (((L' - Q.1.scale : ℤ) : ℝ) / 8)) := by
        rw [← ENNReal.ofReal_pow (Real.rpow_nonneg zero_le_three _),
          ← Real.rpow_mul_natCast zero_le_three]
        congr 2
        push_cast
        ring
      have heQ : 0 ≤ eQ ω Q.1 ^ 2 := sq_nonneg _
      have heQ0 : 0 ≤ eQ ω Q.1 := mul_nonneg (hfac ω Q.1) (add_nonneg (hebar ω Q.1) (hE0 ω Q.1))
      rw [ENNReal.ofReal_mul (mul_nonneg (hvol _) heQ), ENNReal.ofReal_mul (hvol _),
        ENNReal.ofReal_pow heQ0, ENNReal.ofReal_pow hM₁]
      refine (mul_le_mul' le_rfl (pow_le_pow_left' (hω Q.1 Q.2) 2)).trans_eq ?_
      simp only [ha, hX]
      rw [mul_pow, hg, ENNReal.ofReal_mul (hvol Q.1)]
      ring
    have hsq : √(Ci * (2 * (Cm * M.gamma ^ 2))) = √(Ci * (2 * Cm)) * M.gamma := by
      rw [show Ci * (2 * (Cm * M.gamma ^ 2)) = Ci * (2 * Cm) * M.gamma ^ 2 by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hγ0.le]
    have hKb : Ci * (Cn * σp) ^ 2 + √(Ci * (2 * (Cm * M.gamma ^ 2))) ≤ K * (p * M.gamma) := by
      rw [hsq, mul_pow, hσ2, hK, add_mul, mul_assoc Ci]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left hγ0.le hp) (Real.sqrt_nonneg _))
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hKb (sq_nonneg BR)) hS).trans_eq
      ?_
    have hCc' : Cc ≠ 0 := (zero_lt_one.trans_le hCc).ne'
    rw [hA]
    field_simp
  have hAC : A ≤ max 1 (729 * A) :=
    (le_mul_of_one_le_left hA0 (by norm_num)).trans (le_max_right _ _)
  have hone : ENNReal.ofReal (vecNorm ξ) = 1 := by rw [hξ, ENNReal.ofReal_one]
  obtain ⟨Gw, hGw, hGwle, hGwint⟩ := henergy Rw (fun ω ↦ twoW M hs i ω ξ) (Cc * σp)
    (mul_nonneg hCc0 hσ0) hRw (fun y hy ↦ (hexp y hy).1) (hae.mono fun ω hω Q hQ ↦ by
      have h1 := (hω ξ Q hQ).1
      rwa [hone, mul_one] at h1)
  obtain ⟨Gu, hGu, hGule, hGuint⟩ := henergy Ru (fun ω ↦ twoU M n m ω ξ) Cc hCc0 hRu
    (fun y hy ↦ (hexp y hy).2.1) (hae.mono fun ω hω Q hQ ↦ by
      have h1 := (hω ξ Q hQ).2.1
      rwa [hone, mul_one] at h1)
  replace hGwint := hGwint.trans (ENNReal.ofReal_le_ofReal
    (show _ ≤ max 1 (729 * A) * (p * M.gamma) ^ 2 by
      rw [mul_div_cancel_left₀ _ (zero_lt_one.trans_le hCc).ne', hσ2, mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_right hAC (sq_nonneg _)))
  replace hGuint := hGuint.trans (ENNReal.ofReal_le_ofReal
    (show _ ≤ max 1 (729 * A) * (p * M.gamma) by
      rw [div_self (zero_lt_one.trans_le hCc).ne', one_pow, mul_one]
      exact mul_le_mul_of_nonneg_right hAC hpγ0))
  -- the forcing
  have hP2 := hterm Dc (Cc * σp) (mul_nonneg hCc0 hσ0) hDc (fun y hy ↦ (hexp y hy).2.2) P (3 * M₀)
    Cn Cm (by omega) hCn0 hCm0 (fun Q hQ ↦ (hmeas Q hQ).1)
    (fun Q hQ hQl y hy ↦ (hnearf Q hQ hQl y hy).1) (fun Q hQ ↦ (hmom Q hQ).1)
    (fun Q hQ ↦ (hfarm Q hQ).1)
  set τ : ℝ := (3 : ℝ) ^ (-(3 / 2 * ((j : ℝ) * h))) with hτ
  have hτ0 : 0 ≤ τ := Real.rpow_nonneg zero_le_three _
  have hτγ : τ ≤ M.gamma ^ 2 := by
    have h1 : κ * (-Real.logb 3 M.gamma) ≤ (h : ℝ) := by
      have h2 : (blockLength κ M.gamma : ℝ) = (h : ℝ) := by exact_mod_cast hhZ.symm
      rw [← h2, ← abs_of_neg hlogγ]
      exact Int.le_ceil _
    have h3 : M.gamma ^ 2 = (3 : ℝ) ^ (2 * Real.logb 3 M.gamma) := by
      rw [mul_comm, Real.rpow_mul zero_le_three,
        Real.rpow_logb three_pos (by norm_num) hγ0, Real.rpow_two]
    rw [h3, hτ]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have h4 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) j)
    have h5 := mul_le_mul_of_nonneg_right hj.le (neg_nonneg.2 hlogγ.le)
    rw [← mul_assoc] at h4
    linarith only [h4, h5, hlogγ]
  obtain ⟨hGm, hGint⟩ := hsum Dc P _ hDc (fun Q hQ ↦ (hmeas Q hQ).1) hP2
  have hpt : ∀ᵐ ω ∂M.P.toMeasure, whitneyForcingSum (sigmaBar M) W' L'
        (fun Q ↦ patchFactor M₀ (ebar ω Q) (E ω Q)) (twoG M n L m i.1.1 ω ξ) ≤
      ENNReal.ofReal (729 * τ) *
        ∑' Q : whitneyCubes W' L', a Q * (Dc ω ^ 2 * P Q.1 ω ^ 2) := by
    filter_upwards [hae] with ω hω
    rw [whitneyForcingSum, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun Q ↦ ?_
    have h1 := (hω ξ Q.1 Q.2).2.2
    rw [hone, mul_one] at h1
    -- `3^{-2(7/8 - γ)(L - l_Q - 4)} ≤ 3^6 3^{-3jh/2} 3^{(L' - l_Q)/8}`
    have hdecay : ((3 : ℝ) ^ (-((7 / 8 - M.gamma) * ((L - (Q.1.scale + 4) : ℤ) : ℝ)))) ^ 2 ≤
        729 * τ * (3 : ℝ) ^ (((L' - Q.1.scale : ℤ) : ℝ) / 8) := by
      have hl := whitney_scale_le Q.2
      have ht : ((L - (Q.1.scale + 4) : ℤ) : ℝ) =
          (j : ℝ) * h + ((L' - Q.1.scale : ℤ) : ℝ) - 4 := by
        have h2 : L - (Q.1.scale + 4) = (j : ℤ) * h + (L' - Q.1.scale) - 4 := by omega
        rw [h2]
        push_cast
        ring
      have ht0 : (0 : ℝ) ≤ ((L - (Q.1.scale + 4) : ℤ) : ℝ) := by
        exact_mod_cast (by omega : (0 : ℤ) ≤ L - (Q.1.scale + 4))
      have hk0 : (0 : ℝ) ≤ ((L' - Q.1.scale : ℤ) : ℝ) := by
        exact_mod_cast (by omega : (0 : ℤ) ≤ L' - Q.1.scale)
      have h729 : (729 : ℝ) = (3 : ℝ) ^ (6 : ℝ) := by norm_num
      rw [← Real.rpow_mul_natCast zero_le_three, hτ, h729, ← Real.rpow_add three_pos,
        ← Real.rpow_add three_pos]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have h3 := mul_le_mul_of_nonneg_right
        (show (3 / 4 : ℝ) ≤ 7 / 8 - M.gamma by linarith only [hγ256]) ht0
      push_cast at h3 ht hk0 ⊢
      linarith only [h3, ht, hk0]
    have h2 : sizeDelta (sigmaBar M) (Q.1.scale + 4) (cube (cubeCenter Q.1) (Q.1.scale + 4))
          (twoG M n L m i.1.1 ω ξ) ^ 2 ≤ Dc ω ^ 2 * ENNReal.ofReal
          (729 * τ * (3 : ℝ) ^ (((L' - Q.1.scale : ℤ) : ℝ) / 8)) := by
      refine (pow_le_pow_left' h1 2).trans ?_
      rw [mul_pow, ← ENNReal.ofReal_pow (Real.rpow_nonneg zero_le_three _)]
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hdecay)
    refine (mul_le_mul' le_rfl h2).trans_eq ?_
    simp only [ha, hP]
    rw [ENNReal.ofReal_mul (hvol Q.1), ENNReal.ofReal_pow (hfac ω Q.1),
      ENNReal.ofReal_mul (mul_nonneg (by norm_num) hτ0), ENNReal.ofReal_mul (hvol Q.1)]
    ring
  refine ⟨Gw, Gu, _, hGw, hGu, hGm.const_mul (ENNReal.ofReal (729 * τ)),
    hGwle.and (hGule.and hpt), hGwint, hGuint, ?_⟩
  simp only [mul_left_comm (1 + w _) (ENNReal.ofReal (729 * τ))]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul' le_rfl hGint).trans ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hτ0)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : S * ((Cc * σp) ^ 2 * (Ci * Cn ^ 2 + √(Ci * (2 * Cm)))) = A * (p * M.gamma) := by
    rw [mul_pow, hσ2, hA, hK]
    ring
  rw [h1]
  calc 729 * τ * (A * (p * M.gamma)) = 729 * A * (τ * (p * M.gamma)) := by ring
    _ ≤ max 1 (729 * A) * M.gamma ^ 2 :=
        mul_le_mul (le_max_right _ _)
          ((mul_le_of_le_one_right hτ0 hpγ).trans hτγ) (mul_nonneg hτ0 hpγ0)
          (zero_le_one.trans (le_max_left _ _))

/-- The weighted energies for the weights of the cell vectors. -/
theorem exists_loc_energies_of_one_le (d : ℕ) [NeZero d]
    (hd : 2 ≤ d) (cstar κ : ℝ) (hcstar : cstar ∈ Set.Ioc 0 (3 / 2))
    (hκ : κ ∈ Set.Ioo (2 / 3) 1) (j M₀ : ℕ) (hj : 8 < (j : ℝ) * κ) :
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ pressureRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), 1 ≤ b →
      AlmostMonotone M n e e' p κ r 2 b →
    ∀ (L' L m : ℤ), L' = residueScale n (blockLength κ M.gamma) r b →
      L - L' = j * blockLength κ M.gamma → m - L = blockLength κ M.gamma →
    ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m) (ξ : Vec d),
      vecNorm ξ = 1 →
      let W' := cube (latticePt n i.1.2) L'
      let w := locWeight M n e e' p hs.1 i.1.2
      let ebar := fun ω (Q : TriadicCube d) ↦
        patchBarError (fun x k ↦ TwoLevel.cubeError M (1 / 16) x k L ω) Q
      let E := fun (ω : ℤ → ShellField d) (Q : TriadicCube d) ↦ patchSmoothSize γ (fun k ↦
        (shellSize γ k (cube (cubeCenter Q) (Q.scale + 3)) (ω k)).toReal) Q.scale m
      let eQ := fun ω Q ↦ patchError M₀ (ebar ω Q) (E ω Q)
      ∃ Gw Gu Gδ : (ℤ → ShellField d) → ℝ≥0∞,
        AEMeasurable Gw M.P.toMeasure ∧ AEMeasurable Gu M.P.toMeasure ∧
        AEMeasurable Gδ M.P.toMeasure ∧
        (∀ᵐ ω ∂M.P.toMeasure,
          whitneySum W' L' (eQ ω) (twoW M hs i ω ξ) ≤ Gw ω ∧
          whitneySum W' L' (eQ ω) (twoU M n m ω ξ) ≤ Gu ω ∧
          whitneyForcingSum (sigmaBar M) W' L' (fun Q ↦ patchFactor M₀ (ebar ω Q) (E ω Q))
            (twoG M n L m i.1.1 ω ξ) ≤ Gδ ω) ∧
        (∫⁻ ω, (1 + w ω) * Gw ω ∂M.P.toMeasure) ≤ ENNReal.ofReal (C * (p * γ) ^ 2) ∧
        (∫⁻ ω, (1 + w ω) * Gu ω ∂M.P.toMeasure) ≤ ENNReal.ofReal (C * (p * γ)) ∧
        (∫⁻ ω, (1 + w ω) * Gδ ω ∂M.P.toMeasure) ≤ ENNReal.ofReal (C * γ ^ 2) := by
  obtain ⟨c₀, hc₀, H⟩ := (cellWeights_childMoments hd hcstar hκ).exists_of_eventually hd hcstar.1
    (Nat.le_add_left 1 _) ((exists_loc_energies_of_weight d hd cstar κ hcstar hκ j M₀ hj
      le_rfl).mono
      fun _ H ↦ H Unit _)
  obtain ⟨C, hC, H⟩ := H ()
  refine ⟨C, c₀, hC, hc₀, fun c hc ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H c hc
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ p hr M hM hR n e e' he he' r b hb hmono L' L m hL'def hLL hmL hs i ξ hξ
  obtain ⟨hw, hwm, hw1⟩ := locWeight_spec hcstar ⟨hr.1, hr.2.1.trans hγ₀.2⟩ M hM hR he he'
    hr.2.2.1 hmono hs.1 hL'def i.1.2
  exact H γ p hr M hM hR n r b hb L' L m hL'def hLL hmL hs i ξ hξ _ hw hwm hw1

/-- Weighted energies in the original range. -/
theorem exists_loc_energies_of_if (htwo : Interfaces.TwoLevelAStmt) (d : ℕ) [NeZero d]
    (hd : 2 ≤ d) (cstar κ : ℝ) (hcstar : cstar ∈ Set.Ioc 0 (3 / 2))
    (hκ : κ ∈ Set.Ioo (2 / 3) 1) (j M₀ : ℕ) (hj : 8 < (j : ℝ) * κ) :
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), 1 ≤ b →
      AlmostMonotone M n e e' p κ r 2 b →
    ∀ (L' L m : ℤ), L' = residueScale n (blockLength κ M.gamma) r b →
      L - L' = j * blockLength κ M.gamma → m - L = blockLength κ M.gamma →
    ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m) (ξ : Vec d),
      vecNorm ξ = 1 →
      let W' := cube (latticePt n i.1.2) L'
      let w := locWeight M n e e' p hs.1 i.1.2
      let ebar := fun ω (Q : TriadicCube d) ↦
        patchBarError (fun x k ↦ TwoLevel.cubeError M (1 / 16) x k L ω) Q
      let E := fun (ω : ℤ → ShellField d) (Q : TriadicCube d) ↦ patchSmoothSize γ (fun k ↦
        (shellSize γ k (cube (cubeCenter Q) (Q.scale + 3)) (ω k)).toReal) Q.scale m
      let eQ := fun ω Q ↦ patchError M₀ (ebar ω Q) (E ω Q)
      ∃ Gw Gu Gδ : (ℤ → ShellField d) → ℝ≥0∞,
        AEMeasurable Gw M.P.toMeasure ∧ AEMeasurable Gu M.P.toMeasure ∧
        AEMeasurable Gδ M.P.toMeasure ∧
        (∀ᵐ ω ∂M.P.toMeasure,
          whitneySum W' L' (eQ ω) (twoW M hs i ω ξ) ≤ Gw ω ∧
          whitneySum W' L' (eQ ω) (twoU M n m ω ξ) ≤ Gu ω ∧
          whitneyForcingSum (sigmaBar M) W' L' (fun Q ↦ patchFactor M₀ (ebar ω Q) (E ω Q))
            (twoG M n L m i.1.1 ω ξ) ≤ Gδ ω) ∧
        (∫⁻ ω, (1 + w ω) * Gw ω ∂M.P.toMeasure) ≤ ENNReal.ofReal (C * (p * γ) ^ 2) ∧
        (∫⁻ ω, (1 + w ω) * Gu ω ∂M.P.toMeasure) ≤ ENNReal.ofReal (C * (p * γ)) ∧
        (∫⁻ ω, (1 + w ω) * Gδ ω ∂M.P.toMeasure) ≤ ENNReal.ofReal (C * γ ^ 2) := by
  have _ := htwo
  obtain ⟨C, c₀, hC, hc₀, H⟩ := exists_loc_energies_of_one_le d hd cstar κ hcstar hκ j M₀ hj
  refine ⟨C, c₀, hC, hc₀, fun c hc ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H c hc
  exact ⟨γ₀, hγ₀, fun γ p hr ↦ H γ p (admissibleRange_subset_pressureRange κ c γ₀ hr)⟩

end AnomalousScaling.LocalStability
