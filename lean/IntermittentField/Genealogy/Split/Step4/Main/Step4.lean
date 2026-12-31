module

public import IntermittentField.Genealogy.Split.Step4.Cont
public import IntermittentField.Genealogy.Split.Step4.Main.Helpers
public import IntermittentField.Genealogy.Split.Step4.Main.Scale
import IntermittentField.Propagation.Law.BlockLen
import IntermittentField.Genealogy.Split.Seq
import IntermittentField.Genealogy.Split.MomentU
import IntermittentField.Genealogy.Split.Step4.Close
import IntermittentField.Genealogy.Split.Start.Ending
import IntermittentField.Genealogy.Split.Step4.Main.Facts
import IntermittentField.Genealogy.Split.Start.Dens
import IntermittentField.Genealogy.Split.Step4.Meas
import IntermittentField.Genealogy.Split.Step4.Main.Ext
import IntermittentField.Genealogy.Split.Start.Event
public import MatrixChaos.Frozen.Defs.IsEdgeFamily
public import MatrixChaos.Frozen.Defs.RootedMetricTree_edgeProduct
public import MatrixChaos.Frozen.Defs.brownianSL

/-! # Step 4 of Lemma 9.2: the law at the starting scale (`06:84-88`) -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

variable {d : ℕ}

private theorem gnsplit_sq_bound {C u U y : ℝ} (hu : 0 ≤ u) (huU : u ≤ U) (hy : 0 ≤ y) :
    C * u ^ 2 * y ≤ |C| * U ^ 2 * y :=
  mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ hu huU 2) (by positivity)
    (abs_nonneg C)) hy

theorem gnsplit_step4 [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) {k : ℕ} (ih : ∀ k' < k, GnsplitL2 d cstar k') (B : ℝ) :
    ∃ J₁ : ℕ, ∀ J j₀ j₁ : ℕ, J₁ ≤ J → 1 ≤ J → 2 * J + 2 ≤ j₀ → j₁ = j₀ + J + 1 →
    ∀ K R : ℝ, 0 ≤ K → 0 ≤ R → ∀ γ : ℕ → ℝ, (∀ N, 0 < γ N) → Tendsto γ atTop (𝓝 0) →
    ∀ M : ℕ → ABKModel d, (∀ N, IsShellModel (M N) (γ N) cstar) → (∀ N, IsRotationInvariant (M N)) →
    ∀ (n : ℕ → Fin k → ℤ) (r : ℕ → Fin k → Vec d) (m0 lm : ℕ → ℤ), (∀ N i, n N i ≤ m0 N - 2) →
    (∀ N i, molecularRatio (M N).nu (γ N) cstar (n N i + 2) ≤ R) →
    (∀ N i, height (M N).nu (γ N) cstar (m0 N) (n N i) ≤ B) →
    ∀ ν : ℕ → Measure (Vec d), (∀ N, IsProbabilityMeasure (ν N)) →
    (∀ N, ν N ≤ ENNReal.ofReal (K * (3 : ℝ) ^ (-((d : ℤ) * (m0 N - 2)))) •
      volume.restrict (cube (0 : Vec d) (m0 N - 2))) →
    (∀ N i, ∀ᵐ u ∂ν N, u + r N i ∈ cube (0 : Vec d) (m0 N - 2)) →
    (∀ N, lm N ≤ m0 N) → (∃ C : ℝ, ∀ᶠ N in atTop, ((m0 N - lm N : ℤ) : ℝ) ≤ C * blockLength κ (γ N)) →
    ∀ (k' : ℕ) (e : Fin k' → Fin k), Function.Injective e →
    (∀ i, i ∉ Set.range e → ∀ᶠ N in atTop, lm N ≤ n N i) →
    (∀ (a : Fin k') (C : ℕ), ∀ᶠ N in atTop, n N (e a) ≤ lm N - C * blockLength κ (γ N)) →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (cl : Fin k' → ι) (rep : ι → Fin k') (j : ι → ℕ)
      (mem : ∀ c, Fin (j c) → Fin k'), (∀ c, j c < k) → (∀ c, cl (rep c) = c) →
    (∀ c a, cl (mem c a) = c) → (∀ i, ∃ a, mem (cl i) a = i) → (∀ c, ∃ h : 0 < j c, mem c ⟨0, h⟩ = rep c) →
    (∀ᶠ N in atTop, ∀ a b, cl a ≠ cl b → (3 : ℝ) ^ (lm N - 1) ≤ ‖r N (e a) - r N (e b)‖) →
    (∀ C : ℕ, ∀ᶠ N in atTop, ∀ a b, cl a = cl b →
      ‖r N (e a) - r N (e b)‖ ≤ (3 : ℝ) ^ (lm N - C * blockLength κ (γ N))) →
    ∀ lam : Fin k' → Fin k' → ℝ, (∀ a b, Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m0 N)
      (pairScale (m0 N) (r N (e a)) (r N (e b)) (n N (e a)) (n N (e b)))) atTop (𝓝 (lam a b))) →
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
      (T : ∀ c, MatrixChaos.RootedMetricTree (j c)),
    (∀ c, (T c).height = fun a ↦ lam (mem c a) (mem c a)) →
    (∀ c, (T c).branchHeight = fun a b ↦ lam (mem c a) (mem c b)) →
    ∀ (Ω : ι → Type) [∀ c, MeasurableSpace (Ω c)] (P : ∀ c, Measure (Ω c)) [∀ c, IsProbabilityMeasure (P c)]
      (Ξ : ∀ c, Sym2 (T c).V → Ω c → Mat d),
    (∀ c, MatrixChaos.IsEdgeFamily (T c) (P c) (Ξ c) P₀ (MatrixChaos.brownianSL hG₀)) →
    ∀ π₀ : Measure (Fin k → Mat d), IsProbabilityMeasure π₀ →
    (∀ i, i ∉ Set.range e → ∀ᵐ x ∂π₀, x i = 1) →
    (∀ F : ∀ c, (Fin (j c) → Mat d) →ᵇ ℝ, ∫ x, ∏ c, F c (fun a ↦ x (e (mem c a))) ∂π₀ =
      ∏ c, ∫ ω, F c (fun a ↦ (T c).edgeProduct (fun E ↦ Ξ c E ω) ((T c).mark a)) ∂P c) →
    (∀ g : (Fin k → Mat d) →ᵇ ℝ, Tendsto (fun N ↦ ∫ u, ∫ ω, g (gnsplitB (M N) (m0 N) (n N) (r N) u ω)
      ∂(M N).P.toMeasure ∂ν N) atTop (𝓝 (∫ x, g x ∂π₀))) ∧
    (∀ g : ((Fin k → Mat d) × (Fin k → Mat d)) →ᵇ ℝ, Tendsto (fun N ↦ ∫ u, ∫ ω, ∫ ω',
      g (gnsplitB (M N) (m0 N) (n N) (r N) u ω, gnsplitB (M N) (m0 N) (n N) (r N) u ω')
      ∂(M N).P.toMeasure ∂(M N).P.toMeasure ∂ν N) atTop (𝓝 (∫ x, g x ∂π₀.prod π₀))) := by
  obtain ⟨Hs1, hHs1, J1, H1⟩ := gnsplit_ending d hd cstar hcstar κ hκ B
  obtain ⟨Hs2, hHs2, J2, H2⟩ := gnsplit_continuing d hd cstar hcstar κ hκ B
  obtain ⟨Hs3, hHs3, C3, γ3, hγ3, H3⟩ := gnsplit_moment d hd cstar hcstar κ hκ B
  refine ⟨max J1 J2, fun J j₀ j₁ hJ₁ hJ hj₀ hj₁ K R hK hR γ hγ hγ0 M hM hRot n r m0 lm hn hϱ hB ν hν hdens hr hlm
    hbd k' e he hend hfar ι _ _ cl rep j mem hjk hrep hmem hsurj hmem0 hsep hnear lam hlim Ω₀ _ P₀ _ G₀ hG₀ T hT
    hT₂ Ω _ P _ Ξ hΞ π₀ _ hπend hπ ↦ ?_⟩
  obtain ⟨C1, γ1, hγ1, H1'⟩ := H1 J j₀ j₁ ((le_max_left _ _).trans hJ₁) hJ hj₀ hj₁
  obtain ⟨C2, γ2, hγ2, H2'⟩ := H2 J j₀ j₁ ((le_max_right _ _).trans hJ₁) hJ hj₀ hj₁
  obtain ⟨C0, hC0⟩ := hbd
  have hκ0 : 0 < κ := by linarith [hκ.1]
  have hhR := pglaw_blockLength_atTop hκ0 hγ hγ0
  have hγh := pglaw_blockLength_mul hκ.1 hγ hγ0
  set h : ℕ → ℤ := fun N ↦ blockLength κ (γ N) with hhd
  set s : ℕ → ℤ := fun N ↦ min (gnsplitS (lm N) (m0 N) (h N)) (m0 N) with hsd
  set Nq : ℕ → ℕ := fun N ↦ (-((lm N - 2 * h N - m0 N) / h N)).toNat with hNq
  have hj1 : (1 : ℤ) ≤ j₁ := by omega
  have ev1 : ∀ᶠ N in atTop, 1 ≤ h N := (hhR.eventually_ge_atTop 1).mono fun N hN ↦ by exact_mod_cast hN
  have evS : ∀ᶠ N in atTop, s N = gnsplitS (lm N) (m0 N) (h N) ∧ s N ≤ lm N - 2 * h N ∧
      lm N - 3 * h N < s N ∧ m0 N - s N = (Nq N : ℤ) * h N := ev1.mono fun N h1 ↦ by
    have h2 := gnsplitS_le (lm := lm N) (m0 := m0 N) (by omega : 0 < h N)
    have h3 := gnsplitS_gt (lm := lm N) (m0 := m0 N) (by omega : 0 < h N)
    have h4 := gnsplitS_dvd (lm N) (m0 N) (h N)
    have h5 := hlm N
    have hs : s N = gnsplitS (lm N) (m0 N) (h N) := min_eq_left (by omega)
    have hq : 0 ≤ -((lm N - 2 * h N - m0 N) / h N) := by
      by_contra hneg
      nlinarith [mul_neg_of_pos_of_neg (by omega : 0 < h N) (not_le.1 hneg)]
    refine ⟨hs, hs ▸ h2, hs ▸ h3, ?_⟩
    rw [hs, h4, hNq]
    simp only [Int.toNat_of_nonneg hq]
    ring
  have hsm : ∀ N, s N ≤ m0 N := fun N ↦ min_le_right _ _
  have ev2 : ∀ᶠ N in atTop, (γ N ≤ γ1 ∧ γ N ≤ γ2 ∧ γ N ≤ γ3) ∧ (Hs1 * (1 + R) ≤ h N ∧
      Hs2 * (1 + R) ≤ h N ∧ Hs3 * (1 + R) ≤ h N) :=
    ((hγ0.eventually (ge_mem_nhds hγ1)).and ((hγ0.eventually (ge_mem_nhds hγ2)).and
      (hγ0.eventually (ge_mem_nhds hγ3)))).and ((hhR.eventually_ge_atTop _).and
      ((hhR.eventually_ge_atTop _).and (hhR.eventually_ge_atTop _)))
  have ev4 : ∀ᶠ N in atTop, ∀ a, n N (e a) ≤ lm N - ((j₁ + 6 : ℕ) : ℤ) * h N :=
    eventually_all.2 fun a ↦ hfar a (j₁ + 6)
  have ev5 : ∀ᶠ N in atTop, ∀ i, i ∉ Set.range e → lm N ≤ n N i := eventually_all.2 fun i ↦ by
    by_cases hi : i ∈ Set.range e
    · exact Eventually.of_forall fun _ h' ↦ absurd hi h'
    · exact (hend i hi).mono fun N hN _ ↦ hN
  have evM : ∀ᶠ N in atTop, ((m0 N - s N : ℤ) : ℝ) ≤ (C0 + 3) * h N := by
    filter_upwards [hC0, evS] with N h1 h2
    have : ((m0 N - lm N : ℤ) : ℝ) + 3 * h N ≥ ((m0 N - s N : ℤ) : ℝ) := by
      have := h2.2.2.1
      have : ((lm N - 3 * h N : ℤ) : ℝ) < s N := by exact_mod_cast this
      push_cast at this ⊢; linarith
    linarith
  have evNq : ∀ᶠ N in atTop, (Nq N : ℝ) ≤ C0 + 3 := by
    filter_upwards [evM, evS, ev1] with N h1 h2 h3
    have hh : (0 : ℝ) < h N := by exact_mod_cast (by omega : 0 < h N)
    have : ((Nq N : ℤ) : ℝ) * h N = ((m0 N - s N : ℤ) : ℝ) := by rw [h2.2.2.2]; push_cast; ring
    refine le_of_mul_le_mul_right ?_ hh
    push_cast at this h1 ⊢; linarith
  have hstripU : ∀ a a', cl a = cl a' → Tendsto (fun N ↦ (d : ℝ) * K * ‖r N (e a) - r N (e a')‖ *
      (3 : ℝ) ^ (-(s N - 2))) atTop (𝓝 0) := fun a a' hc ↦
    (gnsplit_strip_tendsto (D := (d : ℝ) * K / 2) (by positivity) (fun N ↦ norm_nonneg _) ev1 (evS.mono fun N hN ↦ hN.2.2.1)
      fun C ↦ (hnear C).mono fun N hN ↦ hN a a' hc).congr fun N ↦ by ring
  have hEt : Tendsto (fun N ↦ ν N (gnsplitClassEvent cl (s N) (fun a ↦ r N (e a)))ᶜ) atTop (𝓝 0) :=
    gnsplit_event_compl_tendsto cl (K := K) hK hsm (fun N ↦ gnsplit_dens_of_frozen (hdens N))
      (fun N a ↦ r N (e a)) (fun N a ↦ hr N (e a)) hstripU
  have hEU : ∀ᶠ N in atTop, 1 / 2 ≤ ν N (gnsplitClassEvent cl (s N) (fun a ↦ r N (e a))) := by
    filter_upwards [hEt.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1 / 2))] with N hN
    have := hν N
    have h1 := measure_add_measure_compl (μ := ν N) (measurableSet_gnsplitClassEvent cl (s N) (fun a ↦ r N (e a)))
    by_contra hlt
    have := ENNReal.add_lt_add (not_le.1 hlt) hN
    rw [ENNReal.add_halves] at this
    rw [measure_univ] at h1
    exact absurd h1 (ne_of_lt this)
  have hsepU : ∀ᶠ N in atTop, ∀ a b, cl a ≠ cl b → (Real.sqrt d + 2) * (3 : ℝ) ^ s N ≤ ‖r N (e a) - r N (e b)‖ :=
    (hsep.and (gnsplit_sep_of_large (Real.sqrt d + 2) hhR (evS.mono fun N hN ↦ hN.2.1))).mono
      fun N ⟨h1, h2⟩ a b hab ↦ h2.trans (h1 a b hab)
  have hlimU : ∀ c a b, Tendsto (fun N ↦ height (M N).nu (γ N) cstar (s N)
      (pairScale (s N) (r N (e (mem c a)) - r N (e (rep c))) (r N (e (mem c b)) - r N (e (rep c)))
        (n N (e (mem c a))) (n N (e (mem c b))))) atTop (𝓝 (lam (mem c a) (mem c b))) := by
    intro c a b
    obtain ⟨l, hl⟩ : ∃ l : ℕ → ℤ, ∀ N, l N = pairScale (m0 N) (r N (e (mem c a))) (r N (e (mem c b)))
      (n N (e (mem c a))) (n N (e (mem c b))) := ⟨_, fun _ ↦ rfl⟩
    have hlz : ∀ᶠ N in atTop, l N + 2 < s N := by
      filter_upwards [hnear 6, ev4, ev1, evS] with N h1 h2 h3 h4
      have ha := h2 (mem c a)
      have hb := h2 (mem c b)
      have hd1 : ‖r N (e (mem c a)) - r N (e (mem c b))‖ ≤ (3 : ℝ) ^ (lm N - 6 * h N) := by
        simpa using h1 (mem c a) (mem c b) (by rw [hmem, hmem])
      push_cast at ha hb
      have := gnsplit_pairScale_le (m := m0 N) (z := lm N - 6 * h N) (na := n N (e (mem c a))) (nb := n N (e (mem c b))) (by nlinarith) (by nlinarith) hd1
      have := h4.2.2.1
      rw [hl]
      omega
    have hsh := gnsplit_height_shift (ν := fun N ↦ (M N).nu) (γ := γ) hγ hcstar.1 (m0 := m0) (s := s) (l := l)
      (h := h) (hlz.mono fun N hN ↦ hN.le) hsm ⟨C0 + 3, evM⟩ hγh ((hlim (mem c a) (mem c b)).congr fun N ↦ by rw [hl])
    refine hsh.congr' ?_
    filter_upwards [hlz] with N hN
    have hpt : pairScale (s N) (r N (e (mem c a)) - r N (e (rep c))) (r N (e (mem c b)) - r N (e (rep c)))
        (n N (e (mem c a))) (n N (e (mem c b))) = pairScale (s N) (r N (e (mem c a))) (r N (e (mem c b)))
        (n N (e (mem c a))) (n N (e (mem c b))) := by
      simp only [pairScale, sub_sub_sub_cancel_right]
    rw [hpt, hl, gnsplit_pairScale_of_lt (hsm N) _ _ (by rw [hl] at hN; omega)]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (ev1.and (evS.and (ev2.and (ev4.and (ev5.and (hC0.and
    (evNq.and (hsepU.and hEU))))))))
  have F := fun N : ℕ ↦ hN₀ (N + N₀) (by omega)
  have hγ' : ∀ N, 0 < γ (N + N₀) := fun N ↦ hγ _
  have hγ0' : Tendsto (fun N ↦ γ (N + N₀)) atTop (𝓝 0) := hγ0.comp (tendsto_add_atTop_nat N₀)
  have hsh : ∀ N, s (N + N₀) ≤ m0 (N + N₀) := fun N ↦ hsm _
  have hn1 : ∀ N a, n (N + N₀) (e a) ≤ s (N + N₀) - 2 := fun N a ↦ by
    have h1 := (F N).2.2.2.1 a
    have h2 := (F N).2.1.2.2.1
    have h3 := (F N).1
    push_cast at h1
    nlinarith
  have hn2 : ∀ N a, n (N + N₀) (e a) + 2 + ((j₁ : ℤ) - 1) * blockLength κ (γ (N + N₀)) ≤ s (N + N₀) := fun N a ↦ by
    have h1 := (F N).2.2.2.1 a
    have h2 := (F N).2.1.2.2.1
    have h3 := (F N).1
    push_cast at h1
    nlinarith
  have hprob : ∀ N, IsProbabilityMeasure (ν (N + N₀)) := fun N ↦ hν _
  have hYm : ∀ N, AEMeasurable (fun p : Vec d × (ℤ → ShellField d) ↦
      gnsplitB (M (N + N₀)) (m0 (N + N₀)) (n (N + N₀)) (r (N + N₀)) p.1 p.2)
      ((ν (N + N₀)).prod (M (N + N₀)).P.toMeasure) := fun N ↦
    gnsplitB_aemeasurable (M (N + N₀)) (hn _) (r (N + N₀)) (ν (N + N₀)) (hr _)
  have hXm : ∀ N, AEMeasurable (fun p : Vec d × (ℤ → ShellField d) ↦
      gnsplitBt (M (N + N₀)) (s (N + N₀)) (fun a ↦ n (N + N₀) (e a)) (fun a ↦ r (N + N₀) (e a)) p.1 p.2)
      ((ν (N + N₀)).prod (M (N + N₀)).P.toMeasure) := fun N ↦
    gnsplitBt_aemeasurable (M (N + N₀)) (hn1 N) (hsh N) (fun a ↦ r (N + N₀) (e a)) (ν (N + N₀))
      (fun a ↦ hr _ (e a))
  -- the second moment of `Y`
  have hmomY : ∃ C : ℝ, ∀ᶠ N in atTop, ∫⁻ p : Vec d × (ℤ → ShellField d), ENNReal.ofReal
      (‖gnsplitB (M (N + N₀)) (m0 (N + N₀)) (n (N + N₀)) (r (N + N₀)) p.1 p.2‖ ^ 2)
      ∂(ν (N + N₀)).prod (M (N + N₀)).P.toMeasure ≤ ENNReal.ofReal C :=
    ⟨k * (K * C3), Eventually.of_forall fun N ↦ by
      have := hprob N
      exact H3 R hR (γ (N + N₀)) (hγ' N) (F N).2.2.1.1.2.2 (F N).2.2.1.2.2.2 (M (N + N₀)) (hM _) (hRot _) k
        (n (N + N₀)) (m0 (N + N₀)) (hn _) (hϱ _) (hB _) K hK (ν (N + N₀)) (hprob N)
        (by rw [← gnsplit_dens_form K hK]; exact hdens _) (r (N + N₀)) (hr _)⟩
  -- `L²`-closeness of `Φ 𝔹̃` and `𝔹⁰`
  set D0 : ℝ := K * (|C1| * (1 + C0) ^ 2 + |C2| * (C0 + 3) ^ 2) with hD0
  set δ : ℕ → ℝ := fun N ↦ k * (D0 * (γ (N + N₀) * (h (N + N₀) : ℝ))) with hδd
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa using ((hγh.comp (tendsto_add_atTop_nat N₀)).const_mul D0).const_mul (k : ℝ)
  have hclose : ∀ N, ∫⁻ θ : Vec d × (ℤ → ShellField d), ENNReal.ofReal
      (‖gnsplitExt e (gnsplitBt (M (N + N₀)) (s (N + N₀)) (fun a ↦ n (N + N₀) (e a)) (fun a ↦ r (N + N₀) (e a))
        θ.1 θ.2) - gnsplitB (M (N + N₀)) (m0 (N + N₀)) (n (N + N₀)) (r (N + N₀)) θ.1 θ.2‖ ^ 2)
      ∂(ν (N + N₀)).prod (M (N + N₀)).P.toMeasure ≤ ENNReal.ofReal (δ N) := fun N ↦ by
    have := hprob N
    have hh0 : (0 : ℝ) ≤ h (N + N₀) := by
      have := (F N).1
      exact_mod_cast (by omega : (0 : ℤ) ≤ h (N + N₀))
    have hy : 0 ≤ γ (N + N₀) * (h (N + N₀) : ℝ) := mul_nonneg (hγ' N).le hh0
    have hsub : Measurable fun q : (Fin k → Mat d) × (Fin k → Mat d) ↦ q.1 - q.2 :=
      (continuous_fst.sub continuous_snd).measurable
    have hZ : AEMeasurable (fun θ : Vec d × (ℤ → ShellField d) ↦
        gnsplitB (M (N + N₀)) (m0 (N + N₀)) (n (N + N₀)) (r (N + N₀)) θ.1 θ.2 - gnsplitExt e
          (gnsplitBt (M (N + N₀)) (s (N + N₀)) (fun a ↦ n (N + N₀) (e a)) (fun a ↦ r (N + N₀) (e a)) θ.1 θ.2))
        ((ν (N + N₀)).prod (M (N + N₀)).P.toMeasure) := hsub.comp_aemeasurable
      ((hYm N).prodMk ((continuous_gnsplitExt e).measurable.comp_aemeasurable (hXm N)))
    simp only [norm_sub_rev (gnsplitExt e _)]
    refine (gnsplit_lintegral_norm_sq_le hZ (c := fun _ ↦ ENNReal.ofReal (D0 * (γ (N + N₀) * (h (N + N₀) : ℝ))))
      fun i ↦ ?_).trans ?_
    · have hhp : (0 : ℝ) < h (N + N₀) := by
        have := (F N).1
        exact_mod_cast (by omega : (0 : ℤ) < h (N + N₀))
      by_cases hi : i ∈ Set.range e
      · obtain ⟨a, rfl⟩ := hi
        have hb := H2' R hR (γ (N + N₀)) (hγ' N) (F N).2.2.1.1.2.1 (F N).2.2.1.2.2.1 (M (N + N₀)) (hM _)
          (hRot _) (n (N + N₀) (e a)) (m0 (N + N₀)) (s (N + N₀)) (Nq (N + N₀)) (hϱ _ _)
          (by have := (F N).2.1.2.2.2; simp only [hhd] at this ⊢; linarith) (hn2 N a) (hB _ _)
          (ν (N + N₀)) K hK (hdens _) (r (N + N₀) (e a)) (hr _ _)
        refine le_trans (le_of_eq (lintegral_congr fun θ ↦ ?_)) (hb.trans (ENNReal.ofReal_le_ofReal ?_))
        · simp only [Pi.sub_apply, gnsplitExt_apply he]
          rfl
        · have := gnsplit_sq_bound (C := C2) (Nat.cast_nonneg (Nq (N + N₀))) (F N).2.2.2.2.2.2.1 hy
          nlinarith [mul_nonneg (mul_nonneg (abs_nonneg C1) (sq_nonneg (1 + C0))) hy]
      · have hb := H1' R hR (γ (N + N₀)) (hγ' N) (F N).2.2.1.1.1 (F N).2.2.1.2.1 (M (N + N₀)) (hM _)
          (hRot _) (n (N + N₀) i) (m0 (N + N₀)) (hn _ i) (hϱ _ i) (hB _ i) (ν (N + N₀)) K
          hK (hdens _) (r (N + N₀) i) (hr _ i)
        refine le_trans (le_of_eq (lintegral_congr fun θ ↦ ?_)) (hb.trans (ENNReal.ofReal_le_ofReal ?_))
        · simp only [Pi.sub_apply, gnsplitExt_of_not _ hi]
          rfl
        · have hx0 : 0 ≤ ((m0 (N + N₀) - n (N + N₀) i : ℤ) : ℝ) / h (N + N₀) :=
            div_nonneg (by have := hn (N + N₀) i; exact_mod_cast (by omega : (0 : ℤ) ≤ _)) hhp.le
          have hx1 : ((m0 (N + N₀) - n (N + N₀) i : ℤ) : ℝ) / h (N + N₀) ≤ C0 := by
            rw [div_le_iff₀ hhp]
            have h1 := (F N).2.2.2.2.2.1
            have h2 : ((lm (N + N₀) : ℤ) : ℝ) ≤ n (N + N₀) i := by exact_mod_cast (F N).2.2.2.2.1 i hi
            push_cast at h1 ⊢
            linarith
          have := gnsplit_sq_bound (C := C1) (u := 1 + ((m0 (N + N₀) - n (N + N₀) i : ℤ) : ℝ) / h (N + N₀))
            (U := 1 + C0) (by linarith) (by linarith) hy
          nlinarith [mul_nonneg (mul_nonneg (abs_nonneg C2) (sq_nonneg (C0 + 3))) hy]
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hδd]
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have : ∀ N, IsProbabilityMeasure (ν (N + N₀)) := hprob
  have hrestr : Measurable fun (x : Fin k → Mat d) (a : Fin k') ↦ x (e a) := by fun_prop
  have : IsProbabilityMeasure (π₀.map fun (x : Fin k → Mat d) (a : Fin k') ↦ x (e a)) :=
    (Measure.isProbabilityMeasure_map_iff hrestr.aemeasurable).2 inferInstance
  have hπ' : ∀ F : ∀ c, (Fin (j c) → Mat d) →ᵇ ℝ, ∫ x, ∏ c, F c (fun a ↦ x (mem c a))
      ∂π₀.map (fun (x : Fin k → Mat d) (a : Fin k') ↦ x (e a)) =
      ∏ c, ∫ ω, F c (fun a ↦ (T c).edgeProduct (fun E ↦ Ξ c E ω) ((T c).mark a)) ∂P c := fun F ↦ by
    have hcm : Continuous fun x : Fin k' → Mat d ↦ ∏ c, F c (fun a ↦ x (mem c a)) :=
      continuous_finsetProd _ fun c _ ↦ (F c).continuous.comp
        (continuous_pi fun a ↦ continuous_apply (mem c a) :
          Continuous fun x : Fin k' → Mat d ↦ fun a ↦ x (mem c a))
    rw [integral_map hrestr.aemeasurable hcm.aestronglyMeasurable]
    exact hπ F
  have hpair := fun (hmom : ∃ C : ℝ, ∀ᶠ N in atTop, ∫⁻ q : Vec d × ((ℤ → ShellField d) × (ℤ → ShellField d)),
      ENNReal.ofReal (‖(gnsplitBt (M (N + N₀)) (s (N + N₀)) (fun a ↦ n (N + N₀) (e a)) (fun a ↦ r (N + N₀) (e a))
        q.1 q.2.1, gnsplitBt (M (N + N₀)) (s (N + N₀)) (fun a ↦ n (N + N₀) (e a)) (fun a ↦ r (N + N₀) (e a))
        q.1 q.2.2)‖ ^ 2) ∂(ν (N + N₀)).prod ((M (N + N₀)).P.toMeasure.prod (M (N + N₀)).P.toMeasure) ≤
        ENNReal.ofReal C) (g : ((Fin k' → Mat d) × (Fin k' → Mat d)) →ᵇ ℝ) ↦
    gnsplit_step4_cont hd cstar hcstar cl rep j mem hrep hmem hsurj hmem0 (fun c ↦ ih (j c) (hjk c)) (K := K) (R := R) hK
      (fun N ↦ hγ (N + N₀)) hγ0' (fun N ↦ M (N + N₀)) (fun N ↦ hM _) (fun N ↦ hRot _) (fun N ↦ m0 (N + N₀))
      (fun N ↦ s (N + N₀)) hsh (fun N a ↦ n (N + N₀) (e a)) hn1 (fun N a ↦ hϱ _ _) (fun N ↦ ν (N + N₀))
      (fun N ↦ hdens _) (fun N a ↦ r (N + N₀) (e a)) (fun N a ↦ hr _ _) (fun N ↦ (F N).2.2.2.2.2.2.2.2)
      (fun a a' hc ↦ (hstripU a a' hc).comp (tendsto_add_atTop_nat N₀))
      (fun N a b hab ↦ (F N).2.2.2.2.2.2.2.1 a b hab) (fun c a b ↦ lam (mem c a) (mem c b))
      (fun c a b ↦ (hlimU c a b).comp (tendsto_add_atTop_nat N₀)) Ω₀ P₀ G₀ hG₀ T hT hT₂ Ω P Ξ hΞ _ hπ' hmom g
  have hslut := gnsplit_slutsky_ext (gnsplitExt e) (continuous_gnsplitExt e) (fun x ↦ norm_le_gnsplitExt he x)
    (fun N ↦ ν (N + N₀)) (fun N ↦ (M (N + N₀)).P.toMeasure)
    (fun N θ ↦ gnsplitBt (M (N + N₀)) (s (N + N₀)) (fun a ↦ n (N + N₀) (e a)) (fun a ↦ r (N + N₀) (e a)) θ.1 θ.2)
    (fun N θ ↦ gnsplitB (M (N + N₀)) (m0 (N + N₀)) (n (N + N₀)) (r (N + N₀)) θ.1 θ.2) hXm hYm hδ
    (Eventually.of_forall hclose) hmomY _ hpair
  rw [gnsplit_map_ext he hπend] at hslut
  exact ⟨fun g ↦ (tendsto_add_atTop_iff_nat N₀).1 (hslut.1 g),
    fun g ↦ (tendsto_add_atTop_iff_nat N₀).1 (hslut.2 g)⟩

end IntermittentField
