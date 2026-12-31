module

public import IntermittentField.Genealogy.Split.Law
public import IntermittentField.Genealogy.Split.Moment
public import IntermittentField.Genealogy.Split.Seq
import IntermittentField.Genealogy.Descent.Scales
import IntermittentField.Propagation.Law.BlockLen
import IntermittentField.Genealogy.Descent.Strip

/-! # Second moments of the cell tuple at `U^♯`, along a sequence (`06:92`)

The moments of the cell tuple at the starting point `U^♯` (density at most `2 |□_{s-2}|⁻¹`,
`gnsplitU_le`) are bounded along a sequence of models with `γ N → 0`, for scales `s N` at which the heights are
bounded, `gnsplit_moment_seq`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ}

/-- The density bound of `gnsplitU_le` in the form used by `gnsplit_moment`. -/
theorem gnsplit_dens_form (K : ℝ) (hK : 0 ≤ K) (l : ℤ) :
    ENNReal.ofReal (K * (3 : ℝ) ^ (-((d : ℤ) * l))) • volume.restrict (cube (0 : Vec d) l) =
      (ENNReal.ofReal K / volume (cube (0 : Vec d) l)) • volume.restrict (cube (0 : Vec d) l) := by
  congr 1
  rw [gndesc_strip_volume_cube, ENNReal.ofReal_mul hK, div_eq_mul_inv, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_inv_of_pos (by positivity)]
  congr 2
  rw [zpow_neg, ← zpow_natCast, ← zpow_mul]
  rw [mul_comm]

/-- **Bounded second moments at `U^♯`.** Along a sequence of models with `γ N → 0`, for scales `s N ≥ l_+ + h + 2`
at which the heights are at most `B`, `E ‖𝔹_{□_s, Q_i}‖²` at the starting point `U^♯` is bounded. -/
theorem gnsplit_moment_seq [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) {k : ℕ} {R : ℝ} (hR : 0 ≤ R) (B : ℝ) (γ : ℕ → ℝ)
    (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0)) (M : ℕ → ABKModel d)
    (hM : ∀ N, IsShellModel (M N) (γ N) cstar) (hRot : ∀ N, IsRotationInvariant (M N))
    (n : ℕ → Fin k → ℤ) (r : ℕ → Fin k → Vec d) (lp s : ℕ → ℤ) (hn : ∀ N i, n N i ≤ lp N)
    (hr : ∀ N i, ‖r N i‖ ≤ (3 : ℝ) ^ lp N) (hh : ∀ N, 1 ≤ blockLength κ (γ N))
    (hε : ∀ N, ((3 : ℝ) ^ (lp N + blockLength κ (γ N))) ^ d ≤
      2 * (2 * gnsplitCore (lp N) (blockLength κ (γ N))) ^ d)
    (hs : ∀ N, lp N + blockLength κ (γ N) ≤ s N - 2)
    (hmol : ∀ N i, molecularRatio (M N).nu (γ N) cstar (n N i + 2) ≤ R)
    (hB : ∀ N i, height (M N).nu (γ N) cstar (s N) (n N i) ≤ B) :
    ∃ C : ℝ, ∀ᶠ N in atTop, ∫⁻ p, ENNReal.ofReal (‖gnsplitB (M N) (s N) (n N) (r N) p.1 p.2‖ ^ 2)
      ∂(gnsplitU d (lp N) (blockLength κ (γ N)) (s N)).prod (M N).P.toMeasure ≤ ENNReal.ofReal C := by
  obtain ⟨Hstar, hH, C, γ₀, hγ₀, h⟩ := gnsplit_moment d hd cstar hcstar κ hκ B
  refine ⟨k * (2 * C), ?_⟩
  filter_upwards [(tendsto_order.1 hγ0).2 γ₀ hγ₀,
    (pglaw_blockLength_atTop (κ := κ) (by linarith [hκ.1]) hγ hγ0).eventually_ge_atTop (Hstar * (1 + R))]
    with N h1 h2
  have := gnsplitU_isProbabilityMeasure (d := d) (hh N) (hs N)
  have hdens := gnsplitU_le (d := d) (hh N) (hs N) (hε N)
  rw [gnsplit_dens_form 2 (by norm_num) (s N - 2)] at hdens
  exact h R hR (γ N) (hγ N) h1.le h2 (M N) (hM N) (hRot N) k (n N) (s N)
    (fun i ↦ by linarith [hn N i, hh N, hs N]) (hmol N) (hB N) 2 (by norm_num) _ this hdens (r N)
    (fun i ↦ gnsplitU_ae_mem (hr N) (hs N) i)

/-- **Second moment of a pair of copies.** If `E ‖B‖² ≤ C` for the tuple `B(u, ω)`, then the pair
`(B(u, ω), B(u, ω'))` of two independent copies has `E ‖·‖² ≤ 2 C` (product norm). -/
theorem gnsplit_pair_moment {α Ω' E : Type*} [MeasurableSpace α] [MeasurableSpace Ω'] [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E] {μ : Measure α} {P : Measure Ω'}
    [SFinite μ] [IsProbabilityMeasure P] {B : α × Ω' → E} (hB : AEMeasurable B (μ.prod P)) {C : ℝ} (hC : 0 ≤ C)
    (h : ∫⁻ p, ENNReal.ofReal (‖B p‖ ^ 2) ∂μ.prod P ≤ ENNReal.ofReal C) :
    ∫⁻ p : α × (Ω' × Ω'), ENNReal.ofReal (‖(B (p.1, p.2.1), B (p.1, p.2.2))‖ ^ 2) ∂μ.prod (P.prod P) ≤
      ENNReal.ofReal (C + C) := by
  have h1 : AEMeasurable (fun p : α × (Ω' × Ω') ↦ ENNReal.ofReal (‖B (p.1, p.2.1)‖ ^ 2)) (μ.prod (P.prod P)) :=
    ((gnsplit_ae_fst P hB).norm.pow_const 2).ennreal_ofReal
  have e1 : ∫⁻ p : α × (Ω' × Ω'), ENNReal.ofReal (‖B (p.1, p.2.1)‖ ^ 2) ∂μ.prod (P.prod P) =
      ∫⁻ p, ENNReal.ofReal (‖B p‖ ^ 2) ∂μ.prod P := by
    have := lintegral_map' (μ := μ.prod (P.prod P)) (g := Prod.map id Prod.fst)
      (f := fun p : α × Ω' ↦ ENNReal.ofReal (‖B p‖ ^ 2)) (by rw [gnsplit_map_fst P]; exact (hB.norm.pow_const 2).ennreal_ofReal)
      (measurable_id.prodMap measurable_fst).aemeasurable
    rw [gnsplit_map_fst P] at this; exact this.symm
  have e2 : ∫⁻ p : α × (Ω' × Ω'), ENNReal.ofReal (‖B (p.1, p.2.2)‖ ^ 2) ∂μ.prod (P.prod P) =
      ∫⁻ p, ENNReal.ofReal (‖B p‖ ^ 2) ∂μ.prod P := by
    have := lintegral_map' (μ := μ.prod (P.prod P)) (g := Prod.map id Prod.snd)
      (f := fun p : α × Ω' ↦ ENNReal.ofReal (‖B p‖ ^ 2)) (by rw [gnsplit_map_snd P]; exact (hB.norm.pow_const 2).ennreal_ofReal)
      (measurable_id.prodMap measurable_snd).aemeasurable
    rw [gnsplit_map_snd P] at this; exact this.symm
  refine le_trans ?_ (le_of_eq (ENNReal.ofReal_add hC hC).symm)
  calc _ ≤ ∫⁻ p : α × (Ω' × Ω'), (ENNReal.ofReal (‖B (p.1, p.2.1)‖ ^ 2) +
        ENNReal.ofReal (‖B (p.1, p.2.2)‖ ^ 2)) ∂μ.prod (P.prod P) := by
        refine lintegral_mono fun p ↦ ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Prod.norm_def]
        rcases max_cases ‖B (p.1, p.2.1)‖ ‖B (p.1, p.2.2)‖ with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] <;> nlinarith [sq_nonneg ‖B (p.1, p.2.1)‖, sq_nonneg ‖B (p.1, p.2.2)‖]
    _ ≤ _ := by
        rw [lintegral_add_left' h1, e1, e2]
        exact add_le_add h h

end IntermittentField
