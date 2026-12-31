module

public import AnomalousScaling.Weighted.Defs.Bad
public import AnomalousScaling.Weighted.TransferB.Dilution
public import AnomalousScaling.Weighted.TransferB.Shells
public import AnomalousScaling.Weighted.Defs.ShellSums
public import AnomalousScaling.Root.Defs.Canonical
public import AnomalousScaling.Root.Defs.Shell
import AnomalousScaling.Weighted.TransferB.Fields
import AnomalousScaling.Weighted.Shells.Measurability
import AnomalousScaling.Root.Defs.Measurability
import AnomalousScaling.Root.Defs.JMeasurable
import AnomalousScaling.Root.Near.Radius
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.Prelim.Pullback.Solution
import Algsuperdiff.Section3.Provider.Stream.IncrementLinfty

/-!
# Measurability in the transfer of canonical errors

AZ `sections/08-weighted.tex:433, 443`: the sum over the cubes of a top cube which do not meet
`N_{ρ₂}(v)` is measurable for `𝒰_v` and for `ℒ_w`; the shell sums are measurable for the
`σ`-algebras of the shells which they involve.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField
open Algsuperdiff.Section3
open scoped ENNReal Topology Matrix.Norms.Elementwise

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root AnomalousScaling.TwoLevel

variable {d : ℕ}

/-- A function which is measurable for two `σ`-algebras is measurable for their intersection. -/
theorem transferB_measurable_inf {Ω β : Type*} [MeasurableSpace β] {m₁ m₂ : MeasurableSpace Ω}
    {f : Ω → β} (h₁ : Measurable[m₁] f) (h₂ : Measurable[m₂] f) : Measurable[m₁ ⊓ m₂] f :=
  fun _ hs ↦ MeasurableSpace.measurableSet_inf.2 ⟨h₁ hs, h₂ hs⟩

/-! ### Shells -/

/-- The entries of the shells of scales `k ≤ l` on `U` are `𝓕_{≤l}(U)`-measurable. -/
theorem measurable_shell_sigmaLE (M : ABKModel d) {k l : ℤ} (hk : k ≤ l) {U : Set (Vec d)}
    {x : Vec d} (hx : x ∈ U) (i j : Fin d) :
    Measurable[sigmaLE M l U] fun ω : ℤ → ShellField d ↦ ω k x i j := by
  have h : Measurable[sigmaLE M l U] fun ω : ℤ → ShellField d ↦ ω k x := by
    refine measurable_iff_comap_le.2 (le_trans ?_ le_sup_left)
    exact le_iSup_of_le k (le_iSup_of_le hk (le_iSup_of_le x (le_iSup_of_le hx le_rfl)))
  exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp h)

/-- The entries of the shells of scales above the window are `𝒰_v`-measurable. -/
theorem measurable_shell_outsideSigma (M : ABKModel d) (v : Window d) {k : ℤ} (hk : v.scale < k)
    (x : Vec d) (i j : Fin d) :
    Measurable[outsideSigma M v] fun ω : ℤ → ShellField d ↦ ω k x i j :=
  (ShellField.measurable_eval_entry x i j).comp
    (measurable_iff_comap_le.2 (AnomalousScaling.Root.rootShell_le_outside M v hk))

private theorem transferB_good_outside (M : ABKModel d) (v : Window d) :
    MeasurableSet[outsideSigma M v] {ω | Cutoff.LowerTailGood ω} :=
  (le_sup_left : sigmaGT M v.scale ≤ outsideSigma M v) _
    ((le_sup_right : _ ≤ sigmaGT M v.scale) _
      (MeasurableSpace.measurableSet_generateFrom
        (s := {s | M.P.toMeasure s = 0}) (t := {ω | Cutoff.LowerTailGood ω}ᶜ)
        (ae_iff.1 (Cutoff.ae_lowerTailGood M))).of_compl)

/-- `Z^◇_w` is `ℒ_w`-measurable. -/
theorem measurable_windowShellSum_localSigma [NeZero d] (M : ABKModel d) (γ : ℝ) (w : Window d)
    {c cW : ℤ} (hc : c ≤ cW) :
    Measurable[localSigma M w cW] fun ω ↦ windowShellSum γ c w ω := by
  refine @measurable_windowShellSum d _ (localSigma M w cW) γ c w id fun k hk ↦ ?_
  have hk' : k ≤ cW := (Finset.mem_Ioc.1 hk).2.trans hc
  exact @measurable_windowShellSize_of_eval d _ (localSigma M w cW) γ k w
    (rootNear_isOpen_nbhd w _) (fun ω ↦ ω k)
    fun x hx a b ↦ measurable_shell_sigmaLE M hk' hx a b

/-- `𝔰` is measurable for every `σ`-algebra which makes the shells on an open neighbourhood of
the set measurable. -/
theorem measurable_transferShellSum_of_eval {Ω : Type*} [MeasurableSpace Ω] (γ : ℝ) (c l : ℤ)
    {S U : Set (Vec d)} (hU : IsOpen U) (hS : S ⊆ U) {j : Ω → ℤ → ShellField d}
    (hj : ∀ k ∈ Finset.Ioc c l, ∀ x ∈ U, ∀ a b, Measurable fun ω ↦ j ω k x a b) :
    Measurable fun ω ↦ transferShellSum γ c l S (j ω) :=
  Finset.measurable_fun_sum _ fun k hk ↦
    (measurable_shellSize_of_eval γ k hU hS (j := fun ω ↦ j ω k) (hj k hk)).ennreal_toReal

/-! ### The field away from the child -/

private theorem transferB_shellBand_apply (ω : ℤ → ShellField d) {l c : ℤ} (hl : l ≤ c)
    [Decidable (Cutoff.LowerTailGood ω)] (x : Vec d) :
    shellBand ω l c x =
      if Cutoff.LowerTailGood ω then ∑ k ∈ Finset.Ioc l c, ω k x else 0 := by
  split_ifs with h
  · simp only [shellBand, cutoffSum, dite_eq_left h]
    rw [Cutoff.cutoff_sub_cutoff_eq_finiteShellIncrement ⟨ω, h⟩ hl,
      Cutoff.finiteShellIncrement_apply]
    rfl
  · simp [shellBand, cutoffSum, dite_eq_right h]

/-- The averages of `k_m - k_k`, `k ≥ l_v`, are `𝒰_v`-measurable. -/
theorem measurable_volumeAverage_shellBand_outsideSigma (M : ABKModel d) (v : Window d) {k m : ℤ}
    (hvk : v.scale ≤ k) (hkm : k ≤ m) {G : Set (Vec d)} (hG : MeasurableSet G)
    (hGb : Bornology.IsBounded G) (i j : Fin d) :
    Measurable[outsideSigma M v] fun ω ↦ volumeAverage G (fun y ↦ shellBand ω k m y i j) := by
  classical
  have heq : (fun ω ↦ volumeAverage G (fun y ↦ shellBand ω k m y i j)) =
      fun ω ↦ if Cutoff.LowerTailGood ω then
        ∑ n ∈ Finset.Ioc k m, volumeAverage G (fun y ↦ ω n y i j) else 0 := by
    funext ω
    simp only [transferB_shellBand_apply ω hkm]
    split_ifs
    · have hint : ∀ n : ℤ, IntegrableOn (fun y ↦ ω n y i j) G volume := fun n ↦
        (ContinuousOn.integrableOn_compact hGb.isCompact_closure
          ((continuous_iff_continuousAt.2 fun y ↦
            (ShellField.hasFDerivAt (ω n) y).continuousAt).matrix_elem i j).continuousOn).mono_set
          subset_closure
      have es : ∀ y, (∑ n ∈ Finset.Ioc k m, ω n y) i j =
          ∑ n ∈ Finset.Ioc k m, ω n y i j := fun y ↦ by
        exact Matrix.sum_apply i j _ _
      simp only [es, volumeAverage]
      rw [integral_finsetSum _ fun n _ ↦ hint n, Finset.mul_sum]
    · simp [volumeAverage]
  rw [heq]
  refine Measurable.ite (transferB_good_outside M v) ?_ measurable_const
  refine Finset.measurable_fun_sum _ fun n hn ↦ ?_
  exact measurable_volumeAverage_shell_outsideSigma M v
    (hvk.trans_lt (Finset.mem_Ioc.1 hn).1) hG hGb i j

/-- `a_m` on the closure of an open set which does not meet `N_{ρ₂}(v)` is `𝒰_v`-measurable. -/
theorem measurable_coeffField_closure_outsideSigma (M : ABKModel d) (ν : ℝ) (v : Window d)
    (m : ℤ) {Q : Set (Vec d)} (hQ : IsOpen Q) (hdis : Disjoint Q (v.nbhd (rho2 d))) {x : Vec d}
    (hx : x ∈ closure Q) (i j : Fin d) :
    Measurable[outsideSigma M v] fun ω ↦ coeffField ν m ω x i j := by
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hx
  refine @measurable_of_tendsto_metrizable _ _ (outsideSigma M v) _ _ _ _
    (fun n ω ↦ coeffField ν m ω (u n) i j) _
    (fun n ↦ measurable_coeffField_outsideSigma M ν v m
      (notMem_closure_nbhd_of_disjoint v hQ hdis (hu n)) i j) (tendsto_pi_nhds.2 fun ω ↦ ?_)
  exact (((continuous_coeffField ν m ω).matrix_elem i j).tendsto x).comp hlim

/-- The field of a canonical error of a larger window, on the closure of an open set which does
not meet `N_{ρ₂}(v)`, is `𝒰_v`-measurable. -/
theorem measurable_canonicalField_outsideSigma [NeZero d] (M : ABKModel d) (ν : ℝ)
    (w v : Window d) (hvw : v.scale ≤ w.scale) {cW : ℤ} (hcW : w.scale ≤ cW) (F : Flavor)
    {Q : Set (Vec d)} (hQ : IsOpen Q) (hdis : Disjoint Q (v.nbhd (rho2 d))) {x : Vec d}
    (hx : x ∈ closure Q) (i j : Fin d) :
    Measurable[outsideSigma M v] fun ω ↦ canonicalField ν w cW F ω x i j := by
  set c := F.cutoff w.scale cW with hc
  have hlc : w.scale ≤ c := by
    rw [hc]
    cases F <;> first | exact hcW | exact le_rfl
  have hGd := rotCube_isDomain w.rot.2 w.centre (w.scale + cG d)
  have heq : (fun ω ↦ canonicalField ν w cW F ω x i j) = fun ω ↦ coeffField ν c ω x i j -
      volumeAverage w.bigCube (fun y ↦ shellBand ω w.scale c y i j) := by
    funext ω
    change coeffField ν c ω x i j - volumeAverage w.bigCube
      (fun y ↦ (coeffField ν c ω y - coeffField ν w.scale ω y : Mat d) i j) = _
    have e : ∀ y, (coeffField ν c ω y - coeffField ν w.scale ω y : Mat d) =
        shellBand ω w.scale c y := fun y ↦ by
      rw [coeffField_eq_add_shellBand ν ω w.scale c y, add_sub_cancel_left]
    simp only [e]
  rw [heq]
  exact (measurable_coeffField_closure_outsideSigma M ν v c hQ hdis hx i j).sub
    (measurable_volumeAverage_shellBand_outsideSigma M v hvw hlc hGd.1.measurableSet hGd.2.1 i j)

/-! ### The sum over the far cubes -/

/-- The weighted sum, over the cubes of `R(y + □_t)` which do not meet `N`, of the suprema over
`𝒦_w(𝔯)` is measurable for every `σ`-algebra which makes the field measurable on their
closures. -/
theorem measurable_transfer_far [NeZero d] {mΩ : MeasurableSpace (ℤ → ShellField d)} {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (γ r s : ℝ) (w : Window d) (cW : ℤ) (F : Flavor) (N : Set (Vec d))
    (y : Vec d) (t : ℤ)
    (hsub : ∀ k ≤ t, ∀ Q ∈ triadicSubcubes (w.rot : Mat d) y t k,
      closure Q ⊆ w.nbhd (rhoC d + 3))
    (hm : ∀ k ≤ t, ∀ Q ∈ triadicSubcubes (w.rot : Mat d) y t k, Disjoint Q N →
      ∀ x ∈ closure Q, ∀ i j, Measurable fun ω ↦ canonicalField ν w cW F ω x i j) :
    Measurable fun ω ↦ (∑' n : ℕ, transferWeight s n *
      ⨆ Q ∈ triadicSubcubes (w.rot : Mat d) y t (t - n), ⨆ _ : Disjoint Q N,
        ⨆ K : w.perturbations γ r, ENNReal.ofReal (coarseJ Q
          (fun z ↦ canonicalField ν w cW F ω z + (K.1 z - volumeAverageMat w.bigCube K.1)) σ)) ^
        (1 / 2 : ℝ) := by
  refine (Measurable.tsum fun n ↦ measurable_const.mul ?_).pow_const _
  have hk : t - (n : ℤ) ≤ t := sub_le_self _ (Int.natCast_nonneg n)
  refine Measurable.biSup _ (finite_triadicSubcubes _ _ hk).countable fun Q hQ ↦ ?_
  by_cases hdis : Disjoint Q N
  swap
  · simp only [iSup_neg hdis]
    exact measurable_const
  simp only [iSup_pos hdis]
  have hcl := hsub _ hk Q hQ
  have hmQ := hm _ hk Q hQ hdis
  obtain ⟨z, -, rfl⟩ := hQ
  have hA := fun ω ↦ continuous_symm_canonicalField ν w cW F ω
  have hGd := rotCube_isDomain w.rot.2 w.centre (w.scale + cG d)
  have hGU : w.bigCube ⊆ w.nbhd (rhoC d + 3) := subset_closure.trans w.closure_bigCube_subset
  set Q' := rotCube (w.rot : Mat d) (y + (3 : ℝ) ^ (t - (n : ℤ)) • fun i ↦ (z i : ℝ)) (t - n)
    with hQ'
  set G : (ℤ → ShellField d) → (Vec d → Mat d) → ℝ≥0∞ := fun ω K ↦ ENNReal.ofReal (coarseJ Q'
    (fun v ↦ canonicalField ν w cW F ω v + (K v - volumeAverageMat w.bigCube K)) σ) with hG
  change Measurable fun ω ↦ ⨆ K : w.perturbations γ r, G ω K.1
  have e : (fun ω ↦ ⨆ K : w.perturbations γ r, G ω K.1) =
      fun ω ↦ ⨆ K ∈ w.perturbations γ r, G ω K :=
    funext fun ω ↦ iSup_subtype'' (w.perturbations γ r) (G ω)
  rw [e]
  refine measurable_iSup_coarseJ w.rot.2 hν hσ (A := canonicalField ν w cW F)
    (fun ω ↦ (hA ω).1.continuousOn) (fun ω x _ ↦ ?_) hmQ
    (fun K z ↦ K z - volumeAverageMat w.bigCube K) (w.perturbations γ r)
    (fun K hK x hx ↦ ((hK.1 x (hcl hx)).continuousAt.sub continuousAt_const).continuousWithinAt)
    fun K hK x hx ↦ ?_
  · ext i j
    change (canonicalField ν w cW F ω x i j + canonicalField ν w cW F ω x j i) / 2 =
      ν * (1 : Mat d) i j
    rw [(hA ω).2 x i j, mul_assoc, mul_div_cancel_left₀ _ two_ne_zero]
  · ext i' j'
    have h1' : K x j' i' = -K x i' j' := congrFun (congrFun (hK.2.1 x (hcl hx)) i') j'
    have h2' : volumeAverageMat w.bigCube K j' i' = -volumeAverageMat w.bigCube K i' j' :=
      congrFun (congrFun (matTranspose_volumeAverageMat_of_skew hGd.1.measurableSet
        fun u hu ↦ hK.2.1 u (hGU hu)) i') j'
    change (K x i' j' - volumeAverageMat w.bigCube K i' j' +
      (K x j' i' - volumeAverageMat w.bigCube K j' i')) / 2 = 0
    rw [h1', h2']
    ring

end AnomalousScaling.Weighted
