module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsSingleShellMap
public import IntermittentField.Second.Expand.Delta
import IntermittentField.Second.CompLim.Pointwise
import IntermittentField.Second.CompMom.Basic
import IntermittentField.Second.CompMom.Moments
import IntermittentField.Second.Law.Basic
import AnomalousScaling.Model.Basic.Domains
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Order.Filter.Curry

/-! # (e.second.comp) for independent single-shell maps

Source: *The intermittent field*, `sections/10-second.tex:74-87`. For a composition `U` of
single-shell maps with two marked maps `j₀`, `j₁` of shell indices `k₀`, `k₁`,
`E[sup_{K'} |γ_N⁻¹ δU − c₀² (ψ₁·∇)ψ₀|^p] → 0` if the map `j₁` is applied before the map `j₀`, and
with `(ψ₀·∇)ψ₁` otherwise (`sbcomp_tendsto`); `sbcomp_two` is the two-map case of Theorem 3.15(b) on
`ℙ_N ⊗ Q₀ ⊗ Q₁`.

The pathwise bound is `sbcomp_point`. Its right-hand side tends to `0` in every `L^r` along the
filter "first `N → ∞`, then the modulus radius `δ → 0`" (`Filter.curry`), which gives the claim.
-/

public section

open MeasureTheory Filter Topology Set Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace IntermittentField

noncomputable section

section LpCalculus

variable {α Ω : Type*} [MeasurableSpace Ω] {l : Filter α} {ν : α → Measure Ω}
  {f g : α → Ω → ℝ≥0∞}

/-- `f → 0` in every `L^r` along `l`. -/
private def sbcompNull (l : Filter α) (ν : α → Measure Ω) (f : α → Ω → ℝ≥0∞) : Prop :=
  (∀ a, Measurable (f a)) ∧
    ∀ r : ℝ, 1 ≤ r → Tendsto (fun a ↦ ∫⁻ q, f a q ^ r ∂ν a) l (𝓝 0)

/-- `f` is bounded in every `L^r` along `l`. -/
private def sbcompBdd (l : Filter α) (ν : α → Measure Ω) (f : α → Ω → ℝ≥0∞) : Prop :=
  (∀ a, Measurable (f a)) ∧
    ∀ r : ℝ, 1 ≤ r → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ a in l, ∫⁻ q, f a q ^ r ∂ν a ≤ C

private lemma sbcompNull.bdd (hf : sbcompNull l ν f) : sbcompBdd l ν f :=
  ⟨hf.1, fun r hr ↦ ⟨1, ENNReal.one_ne_top, (hf.2 r hr).eventually_le_const zero_lt_one⟩⟩

private lemma sbcomp_lintegral_add (μ : Measure Ω) {u v : Ω → ℝ≥0∞} (hu : Measurable u) {r : ℝ}
    (hr : 1 ≤ r) :
    ∫⁻ q, (u q + v q) ^ r ∂μ ≤ 2 ^ (r - 1) * (∫⁻ q, u q ^ r ∂μ + ∫⁻ q, v q ^ r ∂μ) := by
  rw [← lintegral_add_left (hu.pow_const r), ← lintegral_const_mul' _ _
    (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hr) ENNReal.ofNat_ne_top)]
  exact lintegral_mono fun q ↦ ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hr

private lemma sbcompNull.add (hf : sbcompNull l ν f) (hg : sbcompNull l ν g) :
    sbcompNull l ν fun a q ↦ f a q + g a q := by
  refine ⟨fun a ↦ (hf.1 a).add (hg.1 a), fun r hr ↦ ?_⟩
  have h := ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞) ^ (r - 1)) ((hf.2 r hr).add (hg.2 r hr))
    (Or.inr (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hr) ENNReal.ofNat_ne_top))
  rw [add_zero, mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    fun a ↦ sbcomp_lintegral_add _ (hf.1 a) hr

private lemma sbcompBdd.add (hf : sbcompBdd l ν f) (hg : sbcompBdd l ν g) :
    sbcompBdd l ν fun a q ↦ f a q + g a q := by
  refine ⟨fun a ↦ (hf.1 a).add (hg.1 a), fun r hr ↦ ?_⟩
  obtain ⟨C, hC, h⟩ := hf.2 r hr
  obtain ⟨C', hC', h'⟩ := hg.2 r hr
  refine ⟨2 ^ (r - 1) * (C + C'), ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hr) ENNReal.ofNat_ne_top)
    (ENNReal.add_ne_top.2 ⟨hC, hC'⟩), ?_⟩
  filter_upwards [h, h'] with a ha ha'
  exact (sbcomp_lintegral_add _ (hf.1 a) hr).trans (mul_le_mul_right (add_le_add ha ha') _)

private lemma sbcomp_holder (μ : Measure Ω) {u v : Ω → ℝ≥0∞} (hu : Measurable u)
    (hv : Measurable v) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ q, (u q * v q) ^ r ∂μ ≤
      (∫⁻ q, u q ^ (r * 2) ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ q, v q ^ (r * 2) ∂μ) ^ (1 / 2 : ℝ) := by
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hr, ENNReal.rpow_mul _ r 2]
  exact ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (hu.pow_const r).aemeasurable (hv.pow_const r).aemeasurable

private lemma sbcompBdd.mul (hf : sbcompBdd l ν f) (hg : sbcompBdd l ν g) :
    sbcompBdd l ν fun a q ↦ f a q * g a q := by
  refine ⟨fun a ↦ (hf.1 a).mul (hg.1 a), fun r hr ↦ ?_⟩
  obtain ⟨C, hC, h⟩ := hf.2 (r * 2) (by linarith)
  obtain ⟨C', hC', h'⟩ := hg.2 (r * 2) (by linarith)
  have h2 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  refine ⟨C ^ (1 / 2 : ℝ) * C' ^ (1 / 2 : ℝ), ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg h2 hC) (ENNReal.rpow_ne_top_of_nonneg h2 hC'), ?_⟩
  filter_upwards [h, h'] with a ha ha'
  exact (sbcomp_holder _ (hf.1 a) (hg.1 a) (zero_le_one.trans hr)).trans
    (mul_le_mul' (ENNReal.rpow_le_rpow ha h2) (ENNReal.rpow_le_rpow ha' h2))

private lemma sbcompNull.mul (hf : sbcompNull l ν f) (hg : sbcompBdd l ν g) :
    sbcompNull l ν fun a q ↦ f a q * g a q := by
  refine ⟨fun a ↦ (hf.1 a).mul (hg.1 a), fun r hr ↦ ?_⟩
  obtain ⟨C, hC, h⟩ := hg.2 (r * 2) (by linarith)
  have h2 : (0 : ℝ) < 1 / 2 := by norm_num
  have ht := ENNReal.Tendsto.mul_const (b := C ^ (1 / 2 : ℝ))
    ((hf.2 (r * 2) (by linarith)).ennrpow_const (1 / 2))
    (Or.inr (ENNReal.rpow_ne_top_of_nonneg h2.le hC))
  rw [ENNReal.zero_rpow_of_pos h2, zero_mul] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [h] with a ha
  exact (sbcomp_holder _ (hf.1 a) (hg.1 a) (zero_le_one.trans hr)).trans
    (mul_le_mul_right (ENNReal.rpow_le_rpow ha h2.le) _)

private lemma sbcompBdd.mul_null (hf : sbcompBdd l ν f) (hg : sbcompNull l ν g) :
    sbcompNull l ν fun a q ↦ f a q * g a q := by
  simpa only [mul_comm] using hg.mul hf

private lemma sbcompBdd.pow [∀ a, IsProbabilityMeasure (ν a)] (hf : sbcompBdd l ν f) (n : ℕ) :
    sbcompBdd l ν fun a q ↦ f a q ^ n := by
  induction n with
  | zero =>
    exact ⟨fun _ ↦ by simp, fun r _ ↦ ⟨1, ENNReal.one_ne_top, Eventually.of_forall fun a ↦ by simp⟩⟩
  | succ n ih => simpa only [pow_succ] using ih.mul hf

private lemma sbcompNull_const [∀ a, IsProbabilityMeasure (ν a)] {c : α → ℝ≥0∞}
    (hc : Tendsto c l (𝓝 0)) : sbcompNull l ν fun a _ ↦ c a := by
  refine ⟨fun _ ↦ measurable_const, fun r hr ↦ ?_⟩
  have h := hc.ennrpow_const r
  rw [ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le hr)] at h
  simpa using h

private lemma sbcompBdd_const [∀ a, IsProbabilityMeasure (ν a)] {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    sbcompBdd l ν fun _ _ ↦ c :=
  ⟨fun _ ↦ measurable_const, fun r hr ↦ ⟨c ^ r,
    ENNReal.rpow_ne_top_of_nonneg (zero_le_one.trans hr) hc, Eventually.of_forall fun a ↦ by simp⟩⟩

private lemma sbcompNull_sum {ι : Type*} (t : Finset ι) {F : ι → α → Ω → ℝ≥0∞}
    (h : ∀ i ∈ t, sbcompNull l ν (F i)) : sbcompNull l ν fun a q ↦ ∑ i ∈ t, F i a q := by
  classical
  induction t using Finset.induction with
  | empty =>
    refine ⟨fun _ ↦ by simp, fun r hr ↦ ?_⟩
    simp only [Finset.sum_empty, ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le hr), lintegral_zero]
    exact tendsto_const_nhds
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private lemma sbcompBdd_sum {ι : Type*} (t : Finset ι) {F : ι → α → Ω → ℝ≥0∞}
    (h : ∀ i ∈ t, sbcompBdd l ν (F i)) : sbcompBdd l ν fun a q ↦ ∑ i ∈ t, F i a q := by
  classical
  induction t using Finset.induction with
  | empty =>
    refine ⟨fun _ ↦ by simp, fun r hr ↦ ⟨0, ENNReal.zero_ne_top, Eventually.of_forall fun a ↦ ?_⟩⟩
    simp [ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le hr)]
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

end LpCalculus

variable {d : ℕ} [NeZero d] {M : ℕ → ABKModel d} {γ : ℕ → ℝ} {cstar : ℝ} {m : ℕ → ℤ} {c₀ : ℝ}
  {μ₀ : Measure (ShellField d)}

omit [NeZero d] in
private theorem sbcomp_le_c1 {f : Vec d → Vec d} {K : Set (Vec d)} {C : ℝ≥0}
    (h : c1NormOn K f ≤ C) {y : Vec d} (hy : y ∈ K) :
    ‖f y‖ ≤ C ∧ ‖fderiv ℝ f y‖ ≤ C := by
  constructor
  · have : ‖f y‖ₑ ≤ (C : ℝ≥0∞) :=
      (le_iSup₂ (f := fun x (_ : x ∈ K) ↦ ‖f x‖ₑ) y hy).trans (le_self_add.trans h)
    exact_mod_cast this
  · have : ‖fderiv ℝ f y‖ₑ ≤ (C : ℝ≥0∞) :=
      (le_iSup₂ (f := fun x (_ : x ∈ K) ↦ ‖fderiv ℝ f x‖ₑ) y hy).trans (le_add_self.trans h)
    exact_mod_cast this

/-- (e.second.comp) for single-shell maps on one probability space `(Ω, R)`; `a` is the later and
`b` the earlier of the two marked maps. -/
private theorem sbcomp_core (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hlaw : ∀ N, (M N).P.toMeasure.map (fun ω ↦ ω 0) = μ₀) {Ω : Type} [MeasurableSpace Ω]
    {R : Measure Ω} [IsProbabilityMeasure R] {n : ℕ} {ι : Fin n → ℕ}
    {Φ : Fin n → ℕ → Bool → (ℤ → ShellField d) → Ω → Vec d → Vec d}
    (hΦ : ∀ j, IsSingleShellMap M γ m (ι j) c₀ R (Φ j)) {j₀ j₁ a b : Fin n} (hj : j₀ ≠ j₁)
    (hab : if j₁ < j₀ then a = j₀ ∧ b = j₁ else a = j₁ ∧ b = j₀) {K' : Set (Vec d)}
    (hK' : IsCompact K') (hK'D : K' ⊆ cube (0 : Vec d) 0) {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun N ↦ ∫⁻ q, (⨆ x ∈ K', ‖(γ N)⁻¹ • sbexpDelta (fun s₀ s₁ ↦
          (List.ofFn fun j ↦ Φ j N (if j = j₀ then s₀ else if j = j₁ then s₁ else true)
            q.1 q.2).foldl (fun F g ↦ g ∘ F) id x) -
        c₀ ^ 2 • fderiv ℝ (shellPotential fun y ↦ unitShell (γ N) (m N) (ι a) q.1
            ((3 : ℝ) ^ ι a • y)) x
          (shellPotential (fun y ↦ unitShell (γ N) (m N) (ι b) q.1 ((3 : ℝ) ^ ι b • y)) x)‖ₑ) ^ p
        ∂((M N).P.toMeasure.prod R)) atTop (𝓝 0) := by
  have hc₀ : 0 < c₀ := (hΦ j₀).1
  have hD : IsOpen (cube (0 : Vec d) 0) := (AnomalousScaling.Model.cube_isDomain _ _).1
  obtain ⟨η, hη, hηD⟩ := hK'.exists_cthickening_subset_open hD hK'D
  set K := Metric.cthickening η K' with hKdef
  have hK : IsCompact K := hK'.cthickening
  have hKD : K ⊆ cube (0 : Vec d) 0 := hηD
  set ψ : Fin n → ℕ → (ℤ → ShellField d) → Vec d → Vec d := fun j N ω ↦
    shellPotential fun y ↦ srlawShell (γ N) (m N) (ι j) ω ((3 : ℝ) ^ ι j • y) with hψ
  have hψeq : ∀ j N ω, (shellPotential fun y ↦ unitShell (γ N) (m N) (ι j) ω
      ((3 : ℝ) ^ ι j • y)) = ψ j N ω := fun j N ω ↦
    congrArg shellPotential (funext fun _ ↦ (srlawShell_apply _ _ _ _ _).symm)
  simp only [hψeq]
  set l : Filter (ℝ × ℕ) := (𝓝[>] (0 : ℝ)).curry atTop with hl
  set ν : ℝ × ℕ → Measure ((ℤ → ShellField d) × Ω) := fun a ↦ (M a.2).P.toMeasure.prod R with hν
  have hνprob : ∀ a, IsProbabilityMeasure (ν a) := fun a ↦ by rw [hν]; infer_instance
  have hfst : Tendsto Prod.fst l (𝓝[>] (0 : ℝ)) := tendsto_fst.mono_left curry_le_prod
  have hsnd : Tendsto Prod.snd l atTop := tendsto_snd.mono_left curry_le_prod
  -- the potentials, the errors of (e.F.maps) and the moduli
  set P : Fin n → ℝ × ℕ → (ℤ → ShellField d) × Ω → ℝ≥0∞ := fun j a q ↦
    c1NormOn K (ψ j a.2 q.1) with hP
  set E : Fin n → Bool → ℝ × ℕ → (ℤ → ShellField d) × Ω → ℝ≥0∞ := fun j s a q ↦
    c1NormOn K (fun x ↦ γ a.2 ^ (-(1 / 2 : ℝ)) • (Φ j a.2 s q.1 q.2 x - x) -
      (if s then c₀ else -c₀) • ψ j a.2 q.1 x) with hE
  set e : Fin n → ℝ × ℕ → (ℤ → ShellField d) × Ω → ℝ≥0∞ := fun j a q ↦
    E j true a q + E j false a q with he
  set w : Fin n → ℝ × ℕ → (ℤ → ShellField d) × Ω → ℝ≥0∞ := fun j a q ↦
    srmeasModulus K (ψ j a.2 q.1) a.1 with hw
  have hPm : ∀ j N, Measurable fun ω ↦ c1NormOn K (ψ j N ω) := fun j N ↦
    sbmom_measurable_c1Norm_shell (measurable_srlawShell (γ N) (m N) (ι j)) (ι j) hKD
  have hPb : ∀ j, sbcompBdd l ν (P j) := by
    intro j
    refine ⟨fun a ↦ (hPm j a.2).comp measurable_fst, fun r hr ↦ ?_⟩
    obtain ⟨C, hC, h⟩ := sbmom_psi_moment M γ hM μ₀ hlaw m (ι j) hK hKD hr
    refine ⟨C, hC, Eventually.of_forall fun a ↦ ?_⟩
    have := h a.2
    simp only [hψeq] at this
    exact (measurePreserving_fst.lintegral_comp ((hPm j a.2).pow_const r)).trans_le this
  have hEn : ∀ j s, sbcompNull l ν (E j s) := by
    intro j s
    refine ⟨fun a ↦ ?_, fun r hr ↦ ?_⟩
    · have := sbmom_measurable_err (hΦ j) a.2 s (γ a.2 ^ (-(1 / 2 : ℝ)))
        (if s then c₀ else -c₀) hKD
      simpa only [hψeq] using this
    · have := (hΦ j).2.2.2.2 K hK hKD r hr s
      simp only [hψeq] at this
      exact this.comp hsnd
  have hen : ∀ j, sbcompNull l ν (e j) := fun j ↦ (hEn j true).add (hEn j false)
  have hwn : ∀ j, sbcompNull l ν (w j) := by
    intro j
    have hm : ∀ N δ, Measurable fun ω ↦ srmeasModulus K (ψ j N ω) δ := fun N δ ↦
      (srmeas_modulus (ι j) hKD δ).comp (measurable_srlawShell (γ N) (m N) (ι j))
    refine ⟨fun a ↦ (hm a.2 a.1).comp measurable_fst, fun r hr ↦ ?_⟩
    have h := sbmom_modulus_moment M γ hM μ₀ hlaw m (ι j) hK hKD hr
    simp only [hψeq] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h.comp (hfst.mono_right nhdsWithin_le_nhds)) (fun _ ↦ zero_le) fun a ↦ ?_
    refine (measurePreserving_fst.lintegral_comp ((hm a.2 a.1).pow_const r)).trans_le ?_
    exact le_iSup (fun N ↦ ∫⁻ ω, srmeasModulus K (ψ j N ω) a.1 ^ r ∂(M N).P.toMeasure) a.2
  set Z : ℝ × ℕ → (ℤ → ShellField d) × Ω → ℝ≥0∞ := fun a q ↦
    ∑ j, (e j a q + 2 * ‖c₀‖ₑ * P j a q) with hZ
  have h2c : (2 : ℝ≥0∞) * ‖c₀‖ₑ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top enorm_ne_top
  have hZb : sbcompBdd l ν Z := sbcompBdd_sum _ fun j _ ↦
    (hen j).bdd.add ((sbcompBdd_const h2c).mul (hPb j))
  -- the three small coefficients
  have hsqrt : Tendsto (fun N ↦ ENNReal.ofReal (√(γ N))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hγ0.sqrt
  have hκ : ∀ {u : ℝ → ℕ → ℝ}, (∀ δ, 0 < δ → Tendsto (u δ) atTop (𝓝 0)) →
      Tendsto (fun a : ℝ × ℕ ↦ ENNReal.ofReal (u a.1 a.2)) l (𝓝 0) := by
    intro u hu
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ eventually_curry_iff.2 ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have h := ENNReal.tendsto_ofReal (hu δ hδ)
    rw [ENNReal.ofReal_zero] at h
    exact h.eventually_le_const hε
  set B : ℝ × ℕ → (ℤ → ShellField d) × Ω → ℝ≥0∞ := fun t q ↦
    ‖c₀‖ₑ * P a t q * e b t q + ‖c₀‖ₑ * e a t q * P b t q + e a t q * e b t q +
      (∑ j, (‖c₀‖ₑ * w j t q + 2 * e j t q)) * Z t q +
      ENNReal.ofReal (√(γ t.2)) * Z t q ^ 3 +
      ENNReal.ofReal (γ t.2 / t.1 ^ 4) * Z t q ^ 4 +
      ENNReal.ofReal (√(γ t.2) / t.1) * Z t q * (‖c₀‖ₑ ^ 2 * P a t q * P b t q) with hB
  have hBn : sbcompNull l ν B := by
    have hc : sbcompBdd l ν fun _ _ ↦ ‖c₀‖ₑ := sbcompBdd_const enorm_ne_top
    have hc2 : sbcompBdd l ν fun _ _ ↦ ‖c₀‖ₑ ^ 2 :=
      sbcompBdd_const (ENNReal.pow_ne_top enorm_ne_top)
    have h2 : sbcompBdd l ν fun _ _ ↦ (2 : ℝ≥0∞) := sbcompBdd_const ENNReal.ofNat_ne_top
    have t1 := (hc.mul (hPb a)).mul_null (hen b)
    have t2 := (hc.mul_null (hen a)).mul (hPb b)
    have t3 := (hen a).mul (hen b).bdd
    have t4 := (sbcompNull_sum Finset.univ fun j _ ↦
      (hc.mul_null (hwn j)).add (h2.mul_null (hen j))).mul hZb
    have t5 := (sbcompNull_const (ν := ν) (hsqrt.comp hsnd)).mul (hZb.pow 3)
    have t6 := (sbcompNull_const (ν := ν) (hκ (u := fun δ N ↦ γ N / δ ^ 4) fun δ _ ↦ by
      simpa using hγ0.div_const (δ ^ 4))).mul (hZb.pow 4)
    have t7 := ((sbcompNull_const (ν := ν) (hκ (u := fun δ N ↦ √(γ N) / δ) fun δ _ ↦ by
      simpa using hγ0.sqrt.div_const δ)).mul hZb).mul ((hc2.mul (hPb a)).mul (hPb b))
    exact (((((t1.add t2).add t3).add t4).add t5).add t6).add t7
  -- the pathwise bound
  have hpt : ∀ δ N q, 0 < δ → δ ≤ η → ∀ x ∈ K',
      ‖(γ N)⁻¹ • sbexpDelta (fun s₀ s₁ ↦
          (List.ofFn fun j ↦ Φ j N (if j = j₀ then s₀ else if j = j₁ then s₁ else true)
            q.1 q.2).foldl (fun F g ↦ g ∘ F) id x) -
        c₀ ^ 2 • fderiv ℝ (ψ a N q.1) x (ψ b N q.1 x)‖ₑ ≤ B (δ, N) q := by
    intro δ N q hδ hδη x hx
    by_cases htop : Z (δ, N) q = ⊤
    · have h1 : ENNReal.ofReal (γ N / δ ^ 4) * Z (δ, N) q ^ 4 = ⊤ := by
        rw [htop, ENNReal.top_pow (by norm_num), ENNReal.mul_top]
        exact (ENNReal.ofReal_pos.2 (div_pos (hγ N) (pow_pos hδ 4))).ne'
      have : B (δ, N) q = ⊤ := by simp only [hB, h1, add_top, top_add]
      rw [this]
      exact le_top
    have hc0 : ‖c₀‖ₑ ≠ 0 := by simpa using hc₀.ne'
    have hZj : ∀ j, e j (δ, N) q + 2 * ‖c₀‖ₑ * P j (δ, N) q ≠ ⊤ := fun j ↦
      ENNReal.sum_ne_top.1 htop j (Finset.mem_univ j)
    have hefin : ∀ j, e j (δ, N) q ≠ ⊤ := fun j ↦ (ENNReal.add_ne_top.1 (hZj j)).1
    have hPfin : ∀ j, P j (δ, N) q ≠ ⊤ := fun j h ↦
      (ENNReal.add_ne_top.1 (hZj j)).2 (by rw [h, ENNReal.mul_top (mul_ne_zero two_ne_zero hc0)])
    have hwfin : ∀ j, w j (δ, N) q ≠ ⊤ := fun j ↦ ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (hPfin j)) (sbmom_modulus_le_c1Norm _ _ _)
    have hPn : ∀ j, ∃ v : ℝ≥0, P j (δ, N) q = v := fun j ↦ ⟨_, (ENNReal.coe_toNNReal (hPfin j)).symm⟩
    have hen' : ∀ j, ∃ v : ℝ≥0, e j (δ, N) q = v := fun j ↦
      ⟨_, (ENNReal.coe_toNNReal (hefin j)).symm⟩
    have hwn' : ∀ j, ∃ v : ℝ≥0, w j (δ, N) q = v := fun j ↦
      ⟨_, (ENNReal.coe_toNNReal (hwfin j)).symm⟩
    choose P' hP' using hPn
    choose e' he' using hen'
    choose w' hw' using hwn'
    have hψ1 : ∀ j, ContDiffOn ℝ 1 (ψ j N q.1) (cube (0 : Vec d) 0) := fun j ↦
      srmeas_contDiffOn_potential ((srlawShell (γ N) (m N) (ι j) q.1).contDiff_two.comp
        (contDiff_const_smul _))
    have hxK' : Metric.closedBall x δ ⊆ K :=
      (Metric.closedBall_subset_closedBall hδη).trans (Metric.closedBall_subset_cthickening hx η)
    have h := sbcomp_point (fun j s ↦ Φ j N s q.1 q.2) (fun j ↦ ψ j N q.1) hj hab (hγ N) hc₀.le
      (fun j s ↦ (hΦ j).2.2.1 N s q.1 q.2) (fun j s ↦ (hΦ j).2.2.2.1 N s q.1 q.2) hψ1 hKD hδ hxK'
      (p := fun j ↦ P' j) (e := fun j ↦ e' j) (w := fun j ↦ w' j)
      (fun j y hy ↦ sbcomp_le_c1 (hP' j).le hy)
      (fun j s y hy ↦ sbcomp_le_c1 (f := fun x ↦ γ N ^ (-(1 / 2 : ℝ)) • (Φ j N s q.1 q.2 x - x) -
          (if s then c₀ else -c₀) • ψ j N q.1 x) (le_trans (by
            cases s
            · exact le_add_self
            · exact le_self_add) (he' j).le) hy)
      (fun j y hy hyx ↦ by
        have hxK : x ∈ K := hxK' (Metric.mem_closedBall_self hδ.le)
        have : ‖fderiv ℝ (ψ j N q.1) y - fderiv ℝ (ψ j N q.1) x‖ₑ ≤ (w' j : ℝ≥0∞) := by
          rw [← hw']
          exact le_iSup₂_of_le y hy (le_iSup₂_of_le x hxK (le_iSup_of_le hyx le_rfl))
        exact_mod_cast this)
    have hZ' : Z (δ, N) q = ((∑ j, (e' j + 2 * ‖c₀‖₊ * P' j) : ℝ≥0) : ℝ≥0∞) := by
      push_cast
      exact Finset.sum_congr rfl fun j _ ↦ by rw [he', hP', enorm_eq_nnnorm]
    have hnorm : ‖c₀‖ = c₀ := Real.norm_of_nonneg hc₀.le
    simp only [hB, hZ', hP', he', hw', enorm_eq_nnnorm c₀, ENNReal.ofReal]
    rw [enorm_eq_nnnorm]
    norm_cast
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _),
      Real.coe_toNNReal _ (div_nonneg (hγ N).le (pow_nonneg hδ.le 4)),
      Real.coe_toNNReal _ (div_nonneg (Real.sqrt_nonneg _) hδ.le), hnorm]
    exact h
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  have h := eventually_curry_iff.1 ((hBn.2 p hp).eventually_le_const hε)
  obtain ⟨δ, hδ, hδ0, hδη⟩ := (h.and (Ioc_mem_nhdsGT hη)).exists
  filter_upwards [hδ] with N hN
  refine (lintegral_mono fun q ↦ ?_).trans hN
  exact ENNReal.rpow_le_rpow (iSup₂_le fun x hx ↦ hpt δ N q hδ0 hδη x hx)
    (zero_le_one.trans hp)

/-- **(e.second.comp) for `n` independent single-shell maps** (10:74-87, (c) convention). `Φ j` is a
single-shell map of index `ι j` and amplitude `c₀` with its own randomness `(Ω' j, Q j)`; `U_{s₀s₁}`
applies the maps in the order `j = 0, …, n−1`, with the sign `s₀` at `j₀` (index `k₀`), `s₁` at `j₁`
(index `k₁`) and `+` elsewhere. If `j₁ < j₀` then, in `L^p` of the uniform norm on a compact
`K' ⊆ D`, `γ_N⁻¹ δU → c₀² (ψ^{[k₁]}·∇)ψ^{[k₀]}`; if `j₀ < j₁` the limit is
`c₀² (ψ^{[k₀]}·∇)ψ^{[k₁]}`. (Neither injectivity of `ι` nor `k₀ ≠ k₁` is needed.) -/
theorem sbcomp_tendsto (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hlaw : ∀ N, (M N).P.toMeasure.map (fun ω ↦ ω 0) = μ₀) {n : ℕ} {ι : Fin n → ℕ}
    {j₀ j₁ : Fin n} {k₀ k₁ : ℕ} (h₀ : ι j₀ = k₀) (h₁ : ι j₁ = k₁) {Ω' : Fin n → Type}
    [∀ j, MeasurableSpace (Ω' j)] (Q : ∀ j, Measure (Ω' j)) [∀ j, IsProbabilityMeasure (Q j)]
    {Φ : ∀ j, ℕ → Bool → (ℤ → ShellField d) → Ω' j → Vec d → Vec d}
    (hΦ : ∀ j, IsSingleShellMap M γ m (ι j) c₀ (Q j) (Φ j)) {K' : Set (Vec d)}
    (hK' : IsCompact K') (hK'D : K' ⊆ cube (0 : Vec d) 0) {p : ℝ} (hp : 1 ≤ p) :
    let ψ : ℕ → ℕ → (ℤ → ShellField d) → Vec d → Vec d := fun N k ω ↦
      shellPotential fun y ↦ unitShell (γ N) (m N) k ω ((3 : ℝ) ^ k • y)
    let U : ℕ → Bool → Bool → (ℤ → ShellField d) → (∀ j, Ω' j) → Vec d → Vec d :=
      fun N s₀ s₁ ω ω' ↦ (List.ofFn fun j : Fin n ↦
        Φ j N (if j = j₀ then s₀ else if j = j₁ then s₁ else true) ω (ω' j)).foldl
          (fun F g ↦ g ∘ F) id
    (j₁ < j₀ → Tendsto (fun N ↦ ∫⁻ q, (⨆ x ∈ K',
        ‖(γ N)⁻¹ • sbexpDelta (fun s₀ s₁ ↦ U N s₀ s₁ q.1 q.2 x) -
          c₀ ^ 2 • fderiv ℝ (ψ N k₀ q.1) x (ψ N k₁ q.1 x)‖ₑ) ^ p
        ∂((M N).P.toMeasure.prod (Measure.pi Q))) atTop (𝓝 0)) ∧
    (j₀ < j₁ → Tendsto (fun N ↦ ∫⁻ q, (⨆ x ∈ K',
        ‖(γ N)⁻¹ • sbexpDelta (fun s₀ s₁ ↦ U N s₀ s₁ q.1 q.2 x) -
          c₀ ^ 2 • fderiv ℝ (ψ N k₁ q.1) x (ψ N k₀ q.1 x)‖ₑ) ^ p
        ∂((M N).P.toMeasure.prod (Measure.pi Q))) atTop (𝓝 0)) := by
  intro ψ U
  subst h₀ h₁
  have hΦ' : ∀ j, IsSingleShellMap M γ m (ι j) c₀ (Measure.pi Q)
      (fun N b ω (ω' : ∀ j, Ω' j) ↦ Φ j N b ω (ω' j)) := fun j ↦
    sbmom_lift (hΦ j) (measurePreserving_eval Q j)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact sbcomp_core hγ hγ0 hM hlaw hΦ' (a := j₀) (b := j₁) h.ne' (by rw [ite_eq_left h]; exact ⟨rfl, rfl⟩)
      hK' hK'D hp
  · exact sbcomp_core hγ hγ0 hM hlaw hΦ' (a := j₁) (b := j₀) h.ne
      (by rw [ite_eq_right h.asymm]; exact ⟨rfl, rfl⟩) hK' hK'D hp

/-- **(e.second.comp) on the space of Theorem 3.15(b)**, `ℙ_N ⊗ (Q₀ ⊗ Q₁)`, both orders: for
`U = Φ₀ ∘ Φ₁` (`Φ₁` applied first), `γ_N⁻¹ δU → c₀² (ψ^{[k₁]}·∇)ψ^{[k₀]}`, and for `U = Φ₁ ∘ Φ₀`,
`γ_N⁻¹ δU → c₀² (ψ^{[k₀]}·∇)ψ^{[k₁]}`, in `L^p` of the uniform norm on a compact `K' ⊆ D`. -/
theorem sbcomp_two (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hlaw : ∀ N, (M N).P.toMeasure.map (fun ω ↦ ω 0) = μ₀) {k₀ k₁ : ℕ} {Ω₀ Ω₁ : Type}
    [MeasurableSpace Ω₀] [MeasurableSpace Ω₁] (Q₀ : Measure Ω₀) (Q₁ : Measure Ω₁)
    [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₁]
    {Φ₀ : ℕ → Bool → (ℤ → ShellField d) → Ω₀ → Vec d → Vec d}
    {Φ₁ : ℕ → Bool → (ℤ → ShellField d) → Ω₁ → Vec d → Vec d}
    (h₀ : IsSingleShellMap M γ m k₀ c₀ Q₀ Φ₀) (h₁ : IsSingleShellMap M γ m k₁ c₀ Q₁ Φ₁)
    {K' : Set (Vec d)} (hK' : IsCompact K') (hK'D : K' ⊆ cube (0 : Vec d) 0) {p : ℝ}
    (hp : 1 ≤ p) :
    let ψ : ℕ → ℕ → (ℤ → ShellField d) → Vec d → Vec d := fun N k ω ↦
      shellPotential fun y ↦ unitShell (γ N) (m N) k ω ((3 : ℝ) ^ k • y)
    Tendsto (fun N ↦ ∫⁻ q, (⨆ x ∈ K',
        ‖(γ N)⁻¹ • sbexpDelta (fun s₀ s₁ ↦ (Φ₀ N s₀ q.1 q.2.1 ∘ Φ₁ N s₁ q.1 q.2.2) x) -
          c₀ ^ 2 • fderiv ℝ (ψ N k₀ q.1) x (ψ N k₁ q.1 x)‖ₑ) ^ p
        ∂((M N).P.toMeasure.prod (Q₀.prod Q₁))) atTop (𝓝 0) ∧
    Tendsto (fun N ↦ ∫⁻ q, (⨆ x ∈ K',
        ‖(γ N)⁻¹ • sbexpDelta (fun s₀ s₁ ↦ (Φ₁ N s₁ q.1 q.2.2 ∘ Φ₀ N s₀ q.1 q.2.1) x) -
          c₀ ^ 2 • fderiv ℝ (ψ N k₁ q.1) x (ψ N k₀ q.1 x)‖ₑ) ^ p
        ∂((M N).P.toMeasure.prod (Q₀.prod Q₁))) atTop (𝓝 0) := by
  intro ψ
  have h₀' := sbmom_lift h₀ (measurePreserving_fst (μ := Q₀) (ν := Q₁))
  have h₁' := sbmom_lift h₁ (measurePreserving_snd (μ := Q₀) (ν := Q₁))
  constructor
  · -- position `0` carries `Φ₁`, position `1` carries `Φ₀`
    exact sbcomp_core hγ hγ0 hM hlaw (ι := ![k₁, k₀])
      (Φ := ![fun N b ω (w : Ω₀ × Ω₁) ↦ Φ₁ N b ω w.2, fun N b ω w ↦ Φ₀ N b ω w.1])
      (Fin.forall_fin_two.2 ⟨h₁', h₀'⟩) (j₀ := 1) (j₁ := 0) (a := 1) (b := 0) (by decide)
      (by decide) hK' hK'D hp
  · exact sbcomp_core hγ hγ0 hM hlaw (ι := ![k₀, k₁])
      (Φ := ![fun N b ω (w : Ω₀ × Ω₁) ↦ Φ₀ N b ω w.1, fun N b ω w ↦ Φ₁ N b ω w.2])
      (Fin.forall_fin_two.2 ⟨h₀', h₁'⟩) (j₀ := 0) (j₁ := 1) (a := 1) (b := 0) (by decide)
      (by decide) hK' hK'D hp

end

end IntermittentField
