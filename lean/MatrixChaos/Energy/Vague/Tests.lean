module

public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UrysohnsLemma

/-! A countable family of nonnegative tests determining convergence of positive
linear functionals on compactly supported continuous functions. -/

public section

open Set Filter Topology TopologicalSpace Metric
open scoped CompactlySupported

namespace MatrixChaos.Energy

variable {S : Type*} [MetricSpace S] [ProperSpace S] [SecondCountableTopology S]

private theorem exists_vague_test_family (o : S) :
    ∃ (χ : ℕ → C_c(S, ℝ)) (g : ℕ → ℕ → C_c(S, ℝ)),
      (∀ N, 0 ≤ χ N) ∧ (∀ N n, 0 ≤ g N n) ∧
      ∀ f : C_c(S, ℝ), 0 ≤ f → ∃ N, ∀ δ > 0, ∃ n,
        ∀ x, |f x - g N n x| ≤ δ * χ N x := by
  classical
  let K (N : ℕ) := closedBall o (N : ℝ)
  have hc (N : ℕ) : IsCompact (K N) := isCompact_closedBall _ _
  have hcut (N : ℕ) : ∃ χ : C_c(S, ℝ), 0 ≤ χ ∧ ∀ x ∈ K N, χ x = 1 := by
    obtain ⟨f, hf, _, hfs, hfr⟩ :=
      exists_continuous_one_zero_of_isCompact (hc N) isClosed_empty (disjoint_empty (K N))
    exact ⟨⟨f, hfs⟩, fun x => (hfr x).1, fun x hx => hf hx⟩
  choose χ hχ hχK using hcut
  let F (N : ℕ) := {f : C_c(S, ℝ) // 0 ≤ f ∧ Function.support f ⊆ K N}
  let R (N : ℕ) (f : F N) : C(K N, ℝ) := f.1.toContinuousMap.restrict (K N)
  let (N : ℕ) : CompactSpace (K N) := isCompact_iff_compactSpace.1 (hc N)
  let (N : ℕ) : TopologicalSpace (F N) := TopologicalSpace.induced (R N) inferInstance
  let (N : ℕ) : SecondCountableTopology (F N) :=
    secondCountableTopology_induced _ _ (R N)
  let (N : ℕ) : Nonempty (F N) := ⟨⟨0, le_rfl, by simp⟩⟩
  refine ⟨χ, fun N n => (denseSeq (F N) n).1, hχ, fun N n => (denseSeq (F N) n).2.1, ?_⟩
  intro f hf
  obtain ⟨r, hr⟩ := f.hasCompactSupport.isCompact.isBounded.subset_closedBall o
  obtain ⟨N, hN⟩ := exists_nat_ge r
  let fN : F N := ⟨f, hf, subset_tsupport _ |>.trans (hr.trans (closedBall_subset_closedBall hN))⟩
  refine ⟨N, fun δ hδ => ?_⟩
  have hn : IsOpen (R N ⁻¹' ball (R N fN) δ) :=
    Metric.isOpen_ball.preimage continuous_induced_dom
  obtain ⟨_, hy, ⟨n, rfl⟩⟩ :=
    (denseRange_denseSeq (F N)).inter_open_nonempty _ hn
      ⟨fN, mem_ball_self hδ⟩
  refine ⟨n, fun x => ?_⟩
  by_cases hx : x ∈ K N
  · have hb := (ContinuousMap.dist_lt_iff hδ).1 (mem_ball.1 hy) ⟨x, hx⟩
    rw [hχK N x hx, mul_one]
    rw [dist_comm, Real.dist_eq] at hb
    exact hb.le
  · have hf0 : f x = 0 := Function.notMem_support.1 (fun h => hx (fN.2.2 h))
    have hg0 : (denseSeq (F N) n).1 x = 0 :=
      Function.notMem_support.1 (fun h => hx ((denseSeq (F N) n).2.2 h))
    rw [hf0, hg0, sub_self, abs_zero]
    exact mul_nonneg hδ.le (hχ N x)

/-- A single countable sequence of nonnegative tests detects convergence of any
family of positive linear functionals, along any nontrivial filter. -/
theorem exists_vague_convergence_tests (o : S) :
    ∃ g : ℕ ⊕ (ℕ × ℕ) → C_c(S, ℝ), (∀ n, 0 ≤ g n) ∧
      ∀ {T : Type} (l : Filter T) [NeBot l] (L : T → C_c(S, ℝ) →ₗ[ℝ] ℝ),
        (∀ t (f : C_c(S, ℝ)), 0 ≤ f → 0 ≤ L t f) →
        (∀ n, ∃ a : ℝ, Tendsto (fun t => L t (g n)) l (𝓝 a)) →
        ∀ f : C_c(S, ℝ), ∃ a : ℝ, Tendsto (fun t => L t f) l (𝓝 a) := by
  obtain ⟨χ, g, hχ, hg, ha⟩ := exists_vague_test_family o
  refine ⟨Sum.elim χ (fun z => g z.1 z.2), ?_, ?_⟩
  · rintro (N | ⟨N, n⟩)
    · exact hχ N
    · exact hg N n
  intro T l _ L hpos hlim
  have hmono (t : T) : Monotone (L t) := by
    intro f g hfg
    have h := hpos t (g - f) (sub_nonneg.mpr hfg)
    rwa [map_sub, sub_nonneg] at h
  have hnonneg (f : C_c(S, ℝ)) (hf : 0 ≤ f) : ∃ a : ℝ, Tendsto (fun t => L t f) l (𝓝 a) := by
    obtain ⟨N, hN⟩ := ha f hf
    obtain ⟨b, hb⟩ := hlim (Sum.inl N)
    change Tendsto (fun t => L t (χ N)) l (𝓝 b) at hb
    let B := |b| + 1
    have hB : 0 < B := by positivity
    have hbound : ∀ᶠ t in l, L t (χ N) ≤ B := by
      filter_upwards [(Metric.tendsto_nhds.1 hb) 1 zero_lt_one] with t ht
      rw [Real.dist_eq, abs_lt] at ht
      dsimp [B]
      linarith [le_abs_self b]
    apply cauchy_map_iff_exists_tendsto.1
    refine Metric.cauchy_iff.2 ⟨by infer_instance, fun ε hε => ?_⟩
    let δ := ε / (4 * B)
    have hδ : 0 < δ := by positivity
    obtain ⟨n, hn⟩ := hN δ hδ
    have hdiff (t : T) : |L t f - L t (g N n)| ≤ δ * L t (χ N) := by
      have hle : f - g N n ≤ δ • χ N := fun x => (le_abs_self _).trans (hn x)
      have hge : -(δ • χ N) ≤ f - g N n := fun x => (abs_le.mp (hn x)).1
      have h₁ := hmono t hle
      have h₂ := hmono t hge
      simpa only [map_sub, map_neg, map_smul, smul_eq_mul, abs_le] using And.intro h₂ h₁
    obtain ⟨a, hga⟩ := hlim (Sum.inr (N, n))
    have hevent : ∀ᶠ t in l, L t (χ N) ≤ B ∧ dist (L t (g N n)) a < ε / 4 :=
      hbound.and ((Metric.tendsto_nhds.1 hga) _ (by positivity))
    refine ⟨(fun t => L t f) '' {t | L t (χ N) ≤ B ∧ dist (L t (g N n)) a < ε / 4},
      ?_, ?_⟩
    · change ∀ᶠ t in l, L t f ∈ (fun t => L t f) ''
        {t | L t (χ N) ≤ B ∧ dist (L t (g N n)) a < ε / 4}
      exact hevent.mono fun t ht => ⟨t, ht, rfl⟩
    have hδB : δ * B = ε / 4 := by
      dsimp [δ]
      field_simp
    have hnear (t : T) (ht : L t (χ N) ≤ B ∧ dist (L t (g N n)) a < ε / 4) :
        dist (L t f) a < ε / 2 := by
      have h₁ : dist (L t f) (L t (g N n)) ≤ ε / 4 := by
        rw [Real.dist_eq, ← hδB]
        exact (hdiff t).trans (mul_le_mul_of_nonneg_left ht.1 hδ.le)
      linarith [dist_triangle (L t f) (L t (g N n)) a, ht.2]
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    linarith [dist_triangle_right (L s f) (L t f) a, hnear s hs, hnear t ht]
  intro f
  let fp := f.nnrealPart.toReal
  let fm := (-f).nnrealPart.toReal
  have hp : (0 : C_c(S, ℝ)) ≤ fp := CompactlySupportedContinuousMap.toReal_nonneg
  have hm : (0 : C_c(S, ℝ)) ≤ fm := CompactlySupportedContinuousMap.toReal_nonneg
  obtain ⟨a, ha⟩ := hnonneg fp hp
  obtain ⟨b, hb⟩ := hnonneg fm hm
  have hf : fp - fm = f := CompactlySupportedContinuousMap.nnrealPart_sub_nnrealPart_neg f
  refine ⟨a - b, ?_⟩
  rw [← hf]
  simpa only [map_sub] using ha.sub hb

end MatrixChaos.Energy
