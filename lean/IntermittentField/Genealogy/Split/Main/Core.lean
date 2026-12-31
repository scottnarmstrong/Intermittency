module

public import IntermittentField.Genealogy.Split.Stmt
public import IntermittentField.Genealogy.Split.Main.Far
public import IntermittentField.Genealogy.Split.Main.Scales
public import IntermittentField.Genealogy.Split.Main.Trunk
public import IntermittentField.Genealogy.Split.Main.Transfer
import IntermittentField.Genealogy.Config.Classes
import MatrixChaos.Frozen.exists_isEdgeFamily
import IntermittentField.Genealogy.Split.Main.Classes
import IntermittentField.Genealogy.Split.Main.Pi0
import IntermittentField.Propagation.Law.BlockLen
import IntermittentField.Genealogy.Config.Start
import IntermittentField.Genealogy.Split.Step4.Main.Step4
import IntermittentField.Genealogy.Split.Step4.Main.ClassTree
import IntermittentField.Genealogy.Split.Seq
import IntermittentField.Heights.PairScale
import IntermittentField.Genealogy.Descent.Scales

/-! # Steps 2-5 of Lemma 9.2 after the choice of the subsequence (`06:66-96`)

`gnsplit_core`: for a sequence of data along which the configuration of `gnsplit_config` is in place (`l_+`, `l_-`,
the relation `near`, `λ_*`), `E |π_U f - π f|² → 0`. The classes, the class trees and `π₀` (`gnsplit_pi0_trunk`),
Step 4 (`gnsplit_step4`, constant `K' = max {K, 2}`), then either `m₀ = m` (`U₀ = U`, `π₀ = π` since `λ_* = 0`) or
`m₀ < m` (`gnsplit_far_l2` at `U^♯`, then the density comparison `gnsplit_transfer`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

variable {d : ℕ}

theorem gnsplit_core [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {k : ℕ} (hk : 1 ≤ k)
    (ih : ∀ k' < k, GnsplitL2 d cstar k') (K R : ℝ)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m : ℕ → ℤ) (n : ℕ → Fin k → ℤ)
    (hn : ∀ N i, n N i ≤ m N - 2)
    (hϱ : ∀ N i, molecularRatio (M N).nu (γ N) cstar (n N i + 2) ≤ R)
    (μ : ℕ → Measure (Vec d)) (hμ : ∀ N, IsProbabilityMeasure (μ N))
    (hdens : ∀ N, μ N ≤ ENNReal.ofReal (K * (3 : ℝ) ^ (-((d : ℤ) * (m N - 2)))) •
      volume.restrict (cube 0 (m N - 2)))
    (r : ℕ → Fin k → Vec d) (hr0 : ∀ N, r N ⟨0, hk⟩ = 0) (hr : ∀ N i, ∀ᵐ u ∂μ N, u + r N i ∈ cube 0 (m N - 2))
    (lam : Fin k → Fin k → ℝ)
    (hlim : ∀ i j, Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N)
      (pairScale (m N) (r N i) (r N j) (n N i) (n N j))) atTop (𝓝 (lam i j)))
    (hh : ∀ N, 1 ≤ blockLength (4 / 5 : ℝ) (γ N))
    (lp lm : ℕ → ℤ) (near : Fin k → Fin k → Prop) (ip jp : Fin k) (lstar : ℝ)
    (cp : ∀ N, pairScale (m N) (r N ip) (r N jp) (n N ip) (n N jp) = lp N ∧
      ∀ i j, pairScale (m N) (r N i) (r N j) (n N i) (n N j) ≤ lp N)
    (clm : ∀ N, lm N ≤ lp N)
    (cbd : ∃ C : ℝ, ∀ᶠ N in atTop, ((lp N - lm N : ℤ) : ℝ) ≤ C * (blockLength (4 / 5 : ℝ) (γ N) : ℝ))
    (cfar : ∀ B : ℝ, ∀ᶠ N in atTop, ∀ i j, ¬ near i j →
      ((pairScale (m N) (r N i) (r N j) (n N i) (n N j) : ℤ) : ℝ) ≤ lm N - B * (blockLength (4 / 5 : ℝ) (γ N) : ℝ))
    (cnear : ∀ᶠ N in atTop, ∀ i j, near i j ↔ lm N ≤ pairScale (m N) (r N i) (r N j) (n N i) (n N j))
    (clp : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (lp N)) atTop (𝓝 lstar))
    (cls : ∀ i j, lstar ≤ lam i j) (cl : ∀ i j, near i j → lam i j = lstar)
    (cdich : Tendsto (fun N ↦ ((m N - 2 - lp N : ℤ) : ℝ) / (blockLength (4 / 5 : ℝ) (γ N) : ℝ)) atTop atTop ∨
      ∃ C : ℝ, ∀ᶠ N in atTop, ((m N - 2 - lp N : ℤ) : ℝ) ≤ C * (blockLength (4 / 5 : ℝ) (γ N) : ℝ))
    (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
    (T : MatrixChaos.RootedMetricTree k) (hT : T.height = fun i ↦ lam i i) (hT₂ : T.branchHeight = lam)
    (Ω₁ : Type) [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
    (Ξ : Sym2 T.V → Ω₁ → Mat d) (hΞ : MatrixChaos.IsEdgeFamily T P₁ Ξ P₀ (MatrixChaos.brownianSL hG₀))
    (f : (Fin k → Mat d) →ᵇ ℝ) :
    Tendsto (fun N ↦ ∫ u, (∫ ω, f (gnsplitB (M N) (m N) (n N) (r N) u ω) ∂(M N).P.toMeasure -
      ∫ ω, f (fun i ↦ T.edgeProduct (fun E ↦ Ξ E ω) (T.mark i)) ∂P₁) ^ 2 ∂μ N) atTop (𝓝 0) := by
  classical
  have : NeZero k := ⟨by omega⟩
  set κ : ℝ := 4 / 5 with hκd
  have hκ : 2 / 3 < κ ∧ κ < 1 := by norm_num [hκd]
  set h : ℕ → ℤ := fun N ↦ blockLength κ (γ N) with hhd
  have hhR : Tendsto (fun N ↦ (h N : ℝ)) atTop atTop := pglaw_blockLength_atTop (by norm_num [hκd]) hγ hγ0
  have hγh : Tendsto (fun N ↦ γ N * (h N : ℝ)) atTop (𝓝 0) := pglaw_blockLength_mul hκ.1 hγ hγ0
  have hh1 : ∀ N, (1 : ℝ) ≤ (h N : ℝ) := fun N ↦ by exact_mod_cast hh N
  -- the classes of the continuing marks
  have hle : ∀ N i j, pairScale (m N) (r N i) (r N j) (n N i) (n N j) ≤ m N - 2 := fun N i j ↦ min_le_left _ _
  have hself : ∀ N i, pairScale (m N) (r N i) (r N i) (n N i) (n N i) = n N i := fun N i ↦
    gnsplit_pairScale_self _ _ (hn N i)
  have hsymm : ∀ N i j, pairScale (m N) (r N i) (r N j) (n N i) (n N j) =
      pairScale (m N) (r N j) (r N i) (n N j) (n N i) := fun N i j ↦ gnsplit_pairScale_comm _ _ _ _ _
  have hpair : ∀ N i j j', pairScale (m N) (r N i) (r N j') (n N i) (n N j') ≤
      max (pairScale (m N) (r N i) (r N j) (n N i) (n N j)) (pairScale (m N) (r N j) (r N j') (n N j) (n N j')) + 1 :=
    fun N i j j' ↦ pairScale_le_max_add_one _ _ _ _ _ _ _
  have hsymm' : ∀ i j, near i j → near j i := fun i j hij ↦
    (gnsplit_near_symm (l := fun N i j ↦ pairScale (m N) (r N i) (r N j) (n N i) (n N j)) hsymm cnear).1 hij
  have htrans : ∀ i j j', ¬ near i j → ¬ near j j' → ¬ near i j' := fun i j j' h1 h2 ↦
    gnsplit_not_near_trans (l := fun N i j ↦ pairScale (m N) (r N i) (r N j) (n N i) (n N j)) (h := fun N ↦ (h N : ℝ))
      hh1 hpair cnear cfar h1 h2
  have hex : ∀ i, ∃ j, near i j := fun i ↦
    gnsplit_exists_near (l := fun N i j ↦ pairScale (m N) (r N i) (r N j) (n N i) (n N j)) (h := fun N ↦ (h N : ℝ))
      hh1 hsymm hpair cnear cfar clm (fun N ↦ (cp N).1) i
  obtain ⟨k', e, he, hrange, ι, _, _, cl', rep, j, mem, hj, hrep, hmcl, hsurj, hmem0, hinj, hcl'⟩ :=
    gnsplit_exists_classes near hsymm' htrans hex
  -- the marks that end, the class trees and the limit law `π₀` of Step 4
  have hlpm : ∀ N, lp N ≤ m N - 2 := fun N ↦ (cp N).1 ▸ hle N ip jp
  have hls0 : 0 ≤ lstar := ge_of_tendsto' clp fun N ↦ gnsplit_height_nonneg (hγ N) hcstar.1 (hlpm N)
  have hendl : ∀ i, i ∉ Set.range e → ∀ j, lam i j = lstar ∧ lam j i = lstar := fun i hi j ↦ by
    have hii : near i i := not_not.1 (fun h' ↦ hi ((hrange i).2 h'))
    have hij : near i j := gnsplit_near_of_ending (l := fun N i j ↦ pairScale (m N) (r N i) (r N j) (n N i) (n N j))
      (fun N i j ↦ by
        rw [hself]
        exact (le_max_left _ _).trans (gndesc_le_pairScale (m N) (r N i) (r N j) (hn N i) (hn N j))) cnear hii j
    exact ⟨cl _ _ hij, cl _ _ (hsymm' _ _ hij)⟩
  have hsepl : ∀ a b, cl' a ≠ cl' b → lam (e a) (e b) = lstar := fun a b hab ↦
    cl _ _ (not_not.1 fun hn' ↦ hab ((hcl' a b).2 hn'))
  have hlsT : ∀ (c : ι) (a b : Fin (j c)), lstar ≤ T.branchHeight (e (mem c a)) (e (mem c b)) := fun c a b ↦ by
    rw [hT₂]; exact cls _ _
  choose Tc hTh hTb using fun c ↦ gnsplit_exists_classTree T (fun a ↦ e (mem c a)) (hlsT c)
  have hT1 : ∀ c a, (Tc c).height a = lam (e (mem c a)) (e (mem c a)) - lstar := fun c a ↦ by
    rw [hTh c, hT₂]
  have hT2 : ∀ c a b, (Tc c).branchHeight a b = lam (e (mem c a)) (e (mem c b)) - lstar := fun c a b ↦ by
    rw [hTb c, hT₂]
  choose Ω Ωi P Ξc hPΞ using fun c ↦ MatrixChaos.exists_isEdgeFamily (Tc c) (MatrixChaos.brownianSL hG₀)
  have hPp : ∀ c, IsProbabilityMeasure (P c) := fun c ↦ (hPΞ c).1
  obtain ⟨π₀, hπ₀, hπend, hπprod, hπlaw⟩ := gnsplit_pi0_trunk hd e he cl' mem hmcl hinj hsurj hG₀ lam hls0 hendl
    hsepl Tc hT1 hT2 (fun c ↦ (hPΞ c).2) hT hT₂ hΞ
  have hmeasE : AEMeasurable (fun ω i ↦ T.edgeProduct (fun E ↦ Ξ E ω) (T.mark i)) P₁ :=
    aemeasurable_pi_iff.2 fun i ↦ gnsplit_aemeasurable_edgeProduct T (fun E hE ↦ (hΞ.law E hE).aemeasurable_fst) _
  set π : Measure (Fin k → Mat d) := P₁.map fun ω i ↦ T.edgeProduct (fun E ↦ Ξ E ω) (T.mark i) with hπd
  have hπp : IsProbabilityMeasure π := inferInstance
  have hfπ : ∫ x, f x ∂π = ∫ ω, f (fun i ↦ T.edgeProduct (fun E ↦ Ξ E ω) (T.mark i)) ∂P₁ :=
    integral_map hmeasE f.continuous.aestronglyMeasurable
  rw [← hfπ]
  -- constants
  set K' : ℝ := max K 2 with hK'd
  set R' : ℝ := max R 0 with hR'd
  have hK0 : 0 ≤ K' := le_trans (by norm_num) (le_max_right _ _)
  have hweak : ∀ (ν : Measure (Vec d)) (K₁ : ℝ) (s : ℤ), K₁ ≤ K' →
      ν ≤ ENNReal.ofReal (K₁ * (3 : ℝ) ^ (-((d : ℤ) * (s - 2)))) • volume.restrict (cube (0 : Vec d) (s - 2)) →
      ν ≤ ENNReal.ofReal (K' * (3 : ℝ) ^ (-((d : ℤ) * (s - 2)))) • volume.restrict (cube (0 : Vec d) (s - 2)) :=
    fun ν K₁ s hK₁ hν ↦ hν.trans (Measure.le_iff.2 fun s' _ ↦ by
      simp only [Measure.smul_apply, smul_eq_mul]
      gcongr)
  set B : ℝ := ∑ i, |lam i i| + 1 with hBd
  have hBlt : ∀ i, lam i i < B := fun i ↦ by
    have := Finset.single_le_sum (f := fun i ↦ |lam i i|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    linarith [le_abs_self (lam i i)]
  obtain ⟨J₁s, hS4⟩ := gnsplit_step4 hd cstar hcstar κ hκ ih B
  obtain ⟨J₁f, hF⟩ := gnsplit_far_l2 hd cstar hcstar κ hκ
  set J : ℕ := max (max J₁s J₁f) 1 with hJd
  set j₀ : ℕ := 2 * J + 2 with hj₀d
  set j₁ : ℕ := j₀ + J + 1 with hj₁d
  have hJ1 : 1 ≤ J := le_max_right _ _
  -- eventual facts for the classes
  have hend : ∀ i, i ∉ Set.range e → ∀ᶠ N in atTop, lm N ≤ n N i := fun i hi ↦ by
    have hii : near i i := not_not.1 (fun h' ↦ hi ((hrange i).2 h'))
    filter_upwards [cnear] with N hN
    have := (hN i i).1 hii
    rwa [hself] at this
  have hfar' : ∀ (a : Fin k') (C : ℕ), ∀ᶠ N in atTop, n N (e a) ≤ lm N - C * h N := fun a C ↦ by
    have hna : ¬ near (e a) (e a) := (hrange _).1 ⟨a, rfl⟩
    filter_upwards [cfar C] with N hN
    have := hN _ _ hna
    rw [hself] at this
    have h2 : ((n N (e a) : ℤ) : ℝ) ≤ ((lm N - C * h N : ℤ) : ℝ) := by push_cast; exact this
    exact_mod_cast h2
  have hsep' : ∀ᶠ N in atTop, ∀ a b, cl' a ≠ cl' b → (3 : ℝ) ^ (lm N - 1) ≤ ‖r N (e a) - r N (e b)‖ := by
    filter_upwards [cnear] with N hN a b hab
    have hnb : near (e a) (e b) := not_not.1 fun hn' ↦ hab ((hcl' a b).2 hn')
    have h1 : lm N ≤ pairScale (m N) (r N (e a)) (r N (e b)) (n N (e a)) (n N (e b)) := (hN _ _).1 hnb
    have h2 : n N (e a) < lm N := by
      have := (hrange _).1 ⟨a, rfl⟩
      rw [hN, hself, not_le] at this
      exact this
    have h3 : n N (e b) < lm N := by
      have := (hrange _).1 ⟨b, rfl⟩
      rw [hN, hself, not_le] at this
      exact this
    have h4 := gndesc_lt_norm_pairScale (m N) (r N (e a)) (r N (e b)) (n N (e a)) (n N (e b))
      (lt_of_lt_of_le (max_lt h2 h3) h1)
    exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by omega)) h4.le
  have hnear' : ∀ C : ℕ, ∀ᶠ N in atTop, ∀ a b, cl' a = cl' b →
      ‖r N (e a) - r N (e b)‖ ≤ (3 : ℝ) ^ (lm N - C * h N) := fun C ↦ by
    filter_upwards [cfar ((C : ℝ) + 1)] with N hN a b hab
    have hN1 := hh N
    have hnb : ¬ near (e a) (e b) := (hcl' a b).1 hab
    have h2 := hN _ _ hnb
    have h3 : pairScale (m N) (r N (e a)) (r N (e b)) (n N (e a)) (n N (e b)) ≤ lm N - C * h N - 1 := by
      have : ((pairScale (m N) (r N (e a)) (r N (e b)) (n N (e a)) (n N (e b)) : ℤ) : ℝ) ≤
          ((lm N - C * h N - 1 : ℤ) : ℝ) := by
        push_cast
        have : (1 : ℝ) ≤ (h N : ℝ) := by exact_mod_cast hN1
        have h4 : ((blockLength κ (γ N) : ℤ) : ℝ) = h N := rfl
        nlinarith
      exact_mod_cast this
    have hlt : pairScale (m N) (r N (e a)) (r N (e b)) (n N (e a)) (n N (e b)) < m N - 2 := by
      have := clm N
      have := hlpm N
      have : (0 : ℤ) ≤ C * h N := mul_nonneg (Int.natCast_nonneg C) (by show 0 ≤ blockLength κ (γ N); omega)
      omega
    exact (gndesc_norm_le_pairScale _ _ _ _ _ hlt).trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
  -- the eventual facts needed for all `N`, and the shift by `N₂`
  have hEB : ∀ᶠ N in atTop, ∀ i, height (M N).nu (γ N) cstar (m N) (n N i) ≤ B := eventually_all.2 fun i ↦ by
    filter_upwards [(hlim i i).eventually (Iio_mem_nhds (hBlt i))] with N hN
    rw [hself] at hN
    exact hN.le
  have hEM : ∀ᶠ N in atTop, (1 / 2 : ℝ) ≤ (1 - 2 * (3 : ℝ) ^ (-h N)) ^ d := by
    filter_upwards [(gnsplitEps_tendsto (d := d) hhR).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with N hN
    unfold gnsplitEps at hN
    linarith [show gnsplitEps d (h N) < 1 / 2 from hN]
  have hEF : ∀ᶠ N in atTop, (Tendsto (fun N ↦ ((m N - 2 - lp N : ℤ) : ℝ) / (h N : ℝ)) atTop atTop) →
      ((j₁ : ℤ) + 2) * h N ≤ m N - 2 - lp N := by
    by_cases hc : Tendsto (fun N ↦ ((m N - 2 - lp N : ℤ) : ℝ) / (h N : ℝ)) atTop atTop
    · filter_upwards [hc.eventually_ge_atTop ((j₁ : ℝ) + 2)] with N hN _
      have := (le_div_iff₀ (by linarith [hh1 N] : (0 : ℝ) < h N)).1 hN
      exact_mod_cast this
    · exact Eventually.of_forall fun N hc' ↦ absurd hc' hc
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hEB.and (hEM.and hEF))
  have hσt : Tendsto (fun N : ℕ ↦ N + N₂) atTop atTop := tendsto_add_atTop_nat N₂
  have sh : ∀ {P : ℕ → Prop}, (∀ᶠ N in atTop, P N) → ∀ᶠ N in atTop, P (N + N₂) := fun hP ↦ hσt.eventually hP
  set γ' : ℕ → ℝ := fun N ↦ γ (N + N₂) with hγ'd
  set M' : ℕ → ABKModel d := fun N ↦ M (N + N₂) with hM'd
  set m' : ℕ → ℤ := fun N ↦ m (N + N₂) with hm'd
  set n' : ℕ → Fin k → ℤ := fun N ↦ n (N + N₂) with hn'd
  set r' : ℕ → Fin k → Vec d := fun N ↦ r (N + N₂) with hr'd
  set μ' : ℕ → Measure (Vec d) := fun N ↦ μ (N + N₂) with hμ'd
  set lp' : ℕ → ℤ := fun N ↦ lp (N + N₂) with hlp'd
  set lm' : ℕ → ℤ := fun N ↦ lm (N + N₂) with hlm'd
  set h' : ℕ → ℤ := fun N ↦ h (N + N₂) with hh'd
  suffices hmain : Tendsto (fun N ↦ ∫ u, (∫ ω, f (gnsplitB (M' N) (m' N) (n' N) (r' N) u ω) ∂(M' N).P.toMeasure -
      ∫ x, f x ∂π) ^ 2 ∂μ' N) atTop (𝓝 0) from (tendsto_add_atTop_iff_nat N₂).1 (by simpa only [hfπ] using hmain)
  have hγ' : ∀ N, 0 < γ' N := fun N ↦ hγ _
  have hγ0' : Tendsto γ' atTop (𝓝 0) := hγ0.comp hσt
  have hM'' : ∀ N, IsShellModel (M' N) (γ' N) cstar := fun N ↦ hM _
  have hRot' : ∀ N, IsRotationInvariant (M' N) := fun N ↦ hRot _
  have hn'' : ∀ N i, n' N i ≤ m' N - 2 := fun N i ↦ hn _ _
  have hϱ' : ∀ N i, molecularRatio (M' N).nu (γ' N) cstar (n' N i + 2) ≤ R' := fun N i ↦
    (hϱ _ _).trans (le_max_left _ _)
  have hμ' : ∀ N, IsProbabilityMeasure (μ' N) := fun N ↦ hμ _
  have hdens'' : ∀ N, μ' N ≤ ENNReal.ofReal (K' * (3 : ℝ) ^ (-((d : ℤ) * (m' N - 2)))) •
      volume.restrict (cube (0 : Vec d) (m' N - 2)) := fun N ↦ hweak _ K _ (le_max_left _ _) (hdens _)
  have hr'' : ∀ N i, ∀ᵐ u ∂μ' N, u + r' N i ∈ cube (0 : Vec d) (m' N - 2) := fun N i ↦ hr _ _
  have hr0' : ∀ N, r' N ⟨0, hk⟩ = 0 := fun N ↦ hr0 _
  have hh' : ∀ N, 1 ≤ h' N := fun N ↦ hh _
  have hhR' : Tendsto (fun N ↦ (h' N : ℝ)) atTop atTop := hhR.comp hσt
  have hlp'n : ∀ N i, n' N i ≤ lp' N := fun N i ↦ by
    have := (cp (N + N₂)).2 i i
    rwa [hself] at this
  have hlp'm : ∀ N, lp' N ≤ m' N - 2 := fun N ↦ hlpm _
  have hBN : ∀ N i, height (M' N).nu (γ' N) cstar (m' N) (n' N i) ≤ B := fun N ↦ (hN₂ (N + N₂) (by omega)).1
  have hlm' : ∀ N, lm' N ≤ lp' N := fun N ↦ clm _
  obtain ⟨C₂, hC₂⟩ := cbd
  have hC₂' : ∀ᶠ N in atTop, ((lp' N - lm' N : ℤ) : ℝ) ≤ max C₂ 0 * (h' N : ℝ) := by
    filter_upwards [sh hC₂] with N hN
    exact hN.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith [hh1 (N + N₂)]))
  have S4 := fun (m0 : ℕ → ℤ) (ν : ℕ → Measure (Vec d)) (hn0 : ∀ N i, n' N i ≤ m0 N - 2)
    (hB0 : ∀ N i, height (M' N).nu (γ' N) cstar (m0 N) (n' N i) ≤ B) (hν : ∀ N, IsProbabilityMeasure (ν N))
    (hdν : ∀ N, ν N ≤ ENNReal.ofReal (K' * (3 : ℝ) ^ (-((d : ℤ) * (m0 N - 2)))) •
      volume.restrict (cube (0 : Vec d) (m0 N - 2)))
    (hrν : ∀ N i, ∀ᵐ u ∂ν N, u + r' N i ∈ cube (0 : Vec d) (m0 N - 2)) (hlm0 : ∀ N, lm' N ≤ m0 N)
    (hbd0 : ∃ C : ℝ, ∀ᶠ N in atTop, ((m0 N - lm' N : ℤ) : ℝ) ≤ C * blockLength κ (γ' N))
    (hlim0 : ∀ a b : Fin k', Tendsto (fun N ↦ height (M' N).nu (γ' N) cstar (m0 N)
      (pairScale (m0 N) (r' N (e a)) (r' N (e b)) (n' N (e a)) (n' N (e b)))) atTop (𝓝 (lam (e a) (e b) - lstar))) ↦
    hS4 J j₀ j₁ ((le_max_left _ _).trans ((le_max_left _ _).trans le_rfl)) hJ1 le_rfl rfl K' R' hK0 (le_max_right _ _) γ'
      hγ' hγ0' M' hM'' hRot' n' r' m0 lm' hn0 hϱ' hB0 ν hν hdν hrν hlm0 hbd0 k' e he
      (fun i hi ↦ sh (hend i hi)) (fun a C ↦ sh (hfar' a C)) ι cl' rep j mem hj hrep hmcl hsurj hmem0 (sh hsep')
      (fun C ↦ sh (hnear' C)) (fun a b ↦ lam (e a) (e b) - lstar) hlim0 Ω₀ P₀ G₀ hG₀ Tc
      (fun c ↦ funext fun a ↦ hT1 c a) (fun c ↦ funext fun a ↦ funext fun b ↦ hT2 c a b) Ω P Ξc
      (fun c ↦ (hPΞ c).2) π₀ hπ₀ hπend hπprod
  have hγh' : Tendsto (fun N ↦ γ' N * (h' N : ℝ)) atTop (𝓝 0) := hγh.comp hσt
  have hstart := fun (m0 : ℕ → ℤ) (hlp0 : ∀ N, lp' N + 2 ≤ m0 N) (hm0 : ∀ N, m0 N ≤ m' N)
    (hbd : ∃ C : ℝ, ∀ᶠ N in atTop, ((m0 N - 2 - lp' N : ℤ) : ℝ) ≤ C * h' N) ↦
    gnsplit_start (ν := fun N ↦ (M' N).nu) (m := m') (lp := lp') (h := h') hγ' hcstar.1 hγh' hlp0 hm0 hbd
      (clp.comp hσt)
  rcases cdich with hfarD | ⟨C₁, hC₁⟩
  · -- `m₀ < m`: Step 5 through `U^♯`
    have hFar : ∀ N, ((j₁ : ℤ) + 2) * h' N ≤ m' N - 2 - lp' N := fun N ↦ (hN₂ (N + N₂) (by omega)).2.2 hfarD
    have hj1 : (1 : ℤ) ≤ j₁ := by omega
    have hF1 : ∀ N, lp' N + h' N + 2 + ((j₁ : ℤ) - 1) * h' N ≤ m' N := fun N ↦ by
      have := hFar N
      have := hh' N
      nlinarith
    have hs0 : ∀ N, lp' N + h' N ≤ m' N - 2 := fun N ↦ by
      have := hFar N
      have := hh' N
      nlinarith
    set m0 : ℕ → ℤ := fun N ↦ gnsplitM0 (lp' N + h' N) (m' N) j₁ (h' N) with hm0d
    have hspec := fun N ↦ gnsplitM0_spec (nst := lp' N + h' N) (m := m' N) (j₁ := j₁) (h := h' N)
      (by have := hh' N; omega) (hF1 N)
    have hm0le : ∀ N, m0 N ≤ m' N := fun N ↦ gnsplitM0_le (by have := hh' N; omega)
    have hm0lo : ∀ N, lp' N + h' N ≤ m0 N - 2 := fun N ↦ by
      have := (hspec N).1
      have := hh' N
      nlinarith
    have hm0hi : ∀ N, m0 N - 2 - lp' N ≤ ((j₁ : ℤ) + 1) * h' N := fun N ↦ by
      have := (hspec N).2.1
      nlinarith
    have hbd0 : ∃ C : ℝ, ∀ᶠ N in atTop, ((m0 N - 2 - lp' N : ℤ) : ℝ) ≤ C * h' N :=
      ⟨(j₁ : ℝ) + 1, Eventually.of_forall fun N ↦ by exact_mod_cast hm0hi N⟩
    obtain ⟨hlog, hlimS, -⟩ := hstart m0 (fun N ↦ by have := hm0lo N; have := hh' N; omega) hm0le hbd0
    have hrn : ∀ N i, ‖r' N i‖ ≤ (3 : ℝ) ^ lp' N := fun N ↦ gnsplit_norm_le_lp hk (r' N) (n' N) (hr0' N)
      (fun i j ↦ (cp (N + N₂)).2 i j) (by have := hFar N; have := hh' N; nlinarith)
    have hε : ∀ N, ((3 : ℝ) ^ (lp' N + h' N)) ^ d ≤ 2 * (2 * gnsplitCore (lp' N) (h' N)) ^ d := fun N ↦
      gnsplit_core_marginal (hN₂ (N + N₂) (by omega)).2.1
    have hpr : ∀ N, IsProbabilityMeasure (gnsplitU d (lp' N) (h' N) (m0 N)) := fun N ↦
      gnsplitU_isProbabilityMeasure (hh' N) (hm0lo N)
    obtain ⟨h1, h2⟩ := S4 m0 (fun N ↦ gnsplitU d (lp' N) (h' N) (m0 N))
      (fun N i ↦ by have := hlp'n N i; have := hm0lo N; have := hh' N; omega)
      (fun N i ↦ (gndesc_height_mono (hγ' N) hcstar.1 (by have := hlp'n N i; have := hm0lo N; have := hh' N; omega)
        (hm0le N)).trans (hBN N i)) hpr
      (fun N ↦ hweak _ 2 _ (le_max_right _ _) (gnsplitU_le (hh' N) (hm0lo N) (hε N)))
      (fun N i ↦ gnsplitU_ae_mem (hrn N) (hm0lo N) i)
      (fun N ↦ by have := hm0lo N; have := hlm' N; have := hlp'm N; have := hh' N; omega)
      ⟨(j₁ : ℝ) + 3 + max C₂ 0, by
        filter_upwards [hC₂'] with N hN
        have h3 : ((m0 N - lm' N : ℤ) : ℝ) = ((m0 N - 2 - lp' N : ℤ) : ℝ) + 2 + ((lp' N - lm' N : ℤ) : ℝ) := by
          push_cast; ring
        have h4 : ((m0 N - 2 - lp' N : ℤ) : ℝ) ≤ ((j₁ : ℝ) + 1) * h' N := by exact_mod_cast hm0hi N
        have h5 : (1 : ℝ) ≤ h' N := by exact_mod_cast hh' N
        have h6 : (h' N : ℝ) = blockLength κ (γ' N) := rfl
        rw [← h6]
        nlinarith [le_max_right C₂ 0]⟩
      (fun a b ↦ by
        refine ((hstart m0 (fun N ↦ by have := hm0lo N; have := hh' N; omega) hm0le hbd0).2.1
          (fun N ↦ pairScale (m' N) (r' N (e a)) (r' N (e b)) (n' N (e a)) (n' N (e b))) (lam (e a) (e b))
          (fun N ↦ (cp (N + N₂)).2 _ _) ((hlim _ _).comp hσt)).congr fun N ↦ ?_
        rw [gnsplit_pairScale_of_lt (hm0le N)]
        have := (cp (N + N₂)).2 (e a) (e b)
        have := hm0lo N
        have := hh' N
        have : pairScale (m' N) (r' N (e a)) (r' N (e b)) (n' N (e a)) (n' N (e b)) ≤ lp' N := (cp (N + N₂)).2 _ _
        omega)
    have hU := hF J j₀ j₁ ((le_max_right _ _).trans (le_max_left _ _)) hJ1 le_rfl rfl k R' B (le_max_right _ _) γ' hγ'
      hγ0' M' hM'' hRot' n' r' lp' h' (fun N ↦ rfl) hlp'n hrn hh' hε hϱ' m' hF1 hBN lstar hls0 hlog π₀ hπ₀ h1 h2 Ω₀ P₀ G₀ hG₀ π hπlaw f
    have hbf : ∀ x : Fin k → Mat d, |f x| ≤ ‖f‖ := fun x ↦ by simpa using f.norm_coe_le_norm x
    exact gnsplit_transfer hK0 hh' hhR' hs0 μ' hdens'' (fun N u ↦ (∫ ω, f (gnsplitB (M' N) (m' N) (n' N) (r' N) u ω)
      ∂(M' N).P.toMeasure - ∫ x, f x ∂π) ^ 2) (fun N ↦ ((gnsplit_measurable_inner (M' N) (m' N) (n' N) (r' N) f).sub_const
      _).pow_const 2) (C := (2 * ‖f‖) ^ 2) (fun N u ↦ sq_nonneg _) (fun N u ↦ gnsplit_integral_sub_sq_le _ π _ _ (fun ω ↦ hbf _) hbf) hU
  · -- `m₀ = m`: `U₀ = U`, `λ_* = 0`, `π₀ = π`
    obtain ⟨-, -, hl0⟩ := hstart m' (fun N ↦ by have := hlp'm N; omega) (fun N ↦ le_rfl) ⟨C₁, sh hC₁⟩
    have hl0' : lstar = 0 := hl0 fun N ↦ rfl
    subst hl0'
    obtain ⟨h1, h2⟩ := S4 m' μ' hn'' hBN hμ' hdens'' hr'' (fun N ↦ by have := hlp'm N; have := hlm' N; omega)
      ⟨max C₁ 0 + max C₂ 0 + 2, by
        filter_upwards [sh hC₁, hC₂'] with N hN1 hN2
        have h5 : (1 : ℝ) ≤ h' N := by exact_mod_cast hh' N
        have h3 : ((m' N - lm' N : ℤ) : ℝ) = ((m' N - 2 - lp' N : ℤ) : ℝ) + 2 + ((lp' N - lm' N : ℤ) : ℝ) := by
          push_cast; ring
        have h6 : (h' N : ℝ) = blockLength κ (γ' N) := rfl
        have h7 : ((m' N - 2 - lp' N : ℤ) : ℝ) ≤ C₁ * h' N := hN1
        rw [← h6]
        nlinarith [le_max_left C₁ 0, le_max_left C₂ 0, le_max_right C₁ 0, le_max_right C₂ 0,
          mul_le_mul_of_nonneg_right (le_max_left C₁ 0) (by linarith : (0 : ℝ) ≤ h' N)]⟩
      (fun a b ↦ by rw [sub_zero]; exact (hlim (e a) (e b)).comp hσt)
    have hπeq : π = π₀ := by
      rw [← hπlaw, Real.toNNReal_zero]
      calc ((π₀.prod P₀).map fun p i ↦ p.1 i * MatrixChaos.brownianSL hG₀ 0 p.2) = (π₀.prod P₀).map Prod.fst := by
            refine Measure.map_congr ?_
            filter_upwards [Measure.quasiMeasurePreserving_snd.ae (gnsplit_brownianSL_zero hG₀)] with p hp
            funext i
            simp [hp]
        _ = π₀ := by rw [Measure.map_fst_prod]; simp
    exact gnsplit_l2_of_laws M' m' n' r' μ' hn'' hr'' π (fun g ↦ by rw [hπeq]; exact h1 g)
      (fun g ↦ by rw [hπeq]; exact h2 g) f

end IntermittentField
