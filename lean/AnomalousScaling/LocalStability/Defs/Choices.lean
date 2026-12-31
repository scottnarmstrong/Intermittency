module

public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.LocalStability.Collar.Expansion
public import AnomalousScaling.LocalStability.Defs.Weight
public import AnomalousScaling.Prelim.RegAB.Triple
public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.TwoLevel.Defs.Config
public import AnomalousScaling.Weighted.Defs.Window
public import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Moment bounds of weights at a choice of the parameters

AZ, Definition 14.1(a) (`sections/14-increments.tex:11`). The admissible expansions and their norms
depend on the parameters of Section 8 (`c_T`, `ε₀`, `δ_cnt`, `C_X`, `s₀`, `E_*`, `C_𝔱`, `N_*`,
`a_*`, `N`, `D`; `08-weighted.tex:6` and Appendix A), which the source fixes once. A choice of them
is an element `P` of `ExpansionParams`.

* `RootBound` and `ChildBound` are the two moment bounds of a `C₁`-weight at the choice `P`,
  `boundedWeights P cstar C₁` is the class of all `C₁`-weights at `P`, and `RootMomentsAt`,
  `ChildMomentsAt` say that a family of classes has the bounds at `P`.
* `choices d cstar κ Nstar` is the filter of the sets which contain every choice whose parameters
  are taken in the order of Appendix A, each small or large enough in terms of the data and the
  parameters before it. As this is a proper filter, finitely many statements which hold for these
  choices have a common one, and it is admissible (`eventually_isAdmissible`). For Lemmas 14.8–14.12
  see `AnomalousScaling.exists_common_choice`.
* `RootMoments` and `ChildMoments` ask for the bounds at every choice; then the family has them
  along the filter (`EveryChoice.eventually`), and it has each conclusion which holds for the
  families with the bounds at these choices (`EveryChoice.exists_of_eventually`).
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Weighted
open scoped ENNReal

namespace AnomalousScaling.LocalStability

/-- A choice of the parameters of Section 8. -/
structure ExpansionParams where
  /-- the number `c_T` of the base radius `𝔯_*` -/
  cT : ℝ
  /-- the threshold `ε₀` of a bad scale -/
  ε₀ : ℝ
  /-- the density `δ_cnt` of bad scales which are not counted -/
  δcnt : ℝ
  /-- the rate `C_X` of the exponential of the count -/
  CX : ℝ
  /-- the smaller exponent `s₀` of the canonical errors -/
  s₀ : ℝ
  /-- the exponent `E_*` of the rare events -/
  Estar : ℝ
  /-- the constant `C_𝔱` of the profiles -/
  Ct : ℝ
  /-- the number `N_*` of blocks between a window and its cutoff -/
  Nstar : ℕ
  /-- the largest rate `a_*` -/
  aStar : ℕ
  /-- the number `N` of factors of a rare event -/
  N : ℕ
  /-- the largest degree `D` -/
  D : ℕ

variable {d : ℕ} [NeZero d] {κ : ℝ}

/-- The bound `E[w Y^p] ≤ (C 𝔫(Y))^p` at the window `V = (I, 3^n z, m_b)`, for every `Y ≥ 0` with
an admissible expansion at a root `(V, c_V)`, at the choice `P`. -/
@[expose] def RootBound (P : ExpansionParams) (cstar : ℝ) (M : ABKModel d) (p : ℝ) (n : ℤ)
    (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ) (z : Fin d → ℤ)
    (w : (ℤ → ShellField d) → ℝ≥0∞) (C : ℝ) : Prop :=
  ∀ l : ℤ, l = residueScale n (blockLength κ M.gamma) r b →
  ∀ (hl : n + 2 ≤ l) (hz : ∀ k, (3 : ℤ) ^ (l - 2 - n).toNat ∣ z k),
  let h := (blockLength κ M.gamma).toNat
  let V := TwoLevel.rootWindow n l z hl hz
  let rs := rStar P.cT cstar M.gamma h
  ∀ (T : Finset ℤ) (cV : ℤ), IsAdapted n h r b T → IsRoot h P.Nstar V cV T →
  ∀ (ι : Type) [Countable ι] (Y : (ℤ → ShellField d) → ℝ≥0∞)
    (E : RootExpansion M M.nu M.gamma (sigmaBar M) P.CX P.δcnt P.ε₀ h T V cV P.s₀ rs ι Y),
    (∀ α, (E.index α).Admissible P.D P.aStar) →
    ∫⁻ ω, Y ω ^ p * w ω ∂completedLaw M ≤
      (ENNReal.ofReal C * E.norm P.CX (radiusProfile P.Ct p M.gamma rs)
        (ENNReal.ofReal (16 * ((P.D : ℝ) + 3) * p))) ^ p

/-- The bound `E[w Y^p] ≤ (C Θ)^p` at the window `V = (I, 3^n z, m_b)`, for every `Θ ≥ 0` and
every `Y ≥ 0` as in Proposition `p.wt.children` for `V`, `c_♯ = m_b` and `Θ`, at the choice `P`. -/
@[expose] def ChildBound (P : ExpansionParams) (cstar : ℝ) (M : ABKModel d) (p : ℝ) (n : ℤ)
    (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ) (z : Fin d → ℤ)
    (w : (ℤ → ShellField d) → ℝ≥0∞) (C : ℝ) : Prop :=
  ∀ l : ℤ, l = residueScale n (blockLength κ M.gamma) r b →
  ∀ (hl : n + 2 ≤ l) (hz : ∀ k, (3 : ℤ) ^ (l - 2 - n).toNat ∣ z k),
  let h := (blockLength κ M.gamma).toNat
  let rs := rStar P.cT cstar M.gamma h
  let V := TwoLevel.rootWindow n l z hl hz
  ∀ T : Finset ℤ, IsMarkedScales h T → (∀ a : ℕ, a ≤ b → residueScale n h r a ∈ T) →
  ∀ (Y : (ℤ → ShellField d) → ℝ≥0∞) (Θ : ℝ), 0 ≤ Θ → AEMeasurable Y M.P.toMeasure →
    (∀ y ∈ cellIndex d 0 h,
      HasLocExpansion (completedLaw M) (outsideSigma M (childWindow h V y))
        (rootCountExp M.nu (sigmaBar M) P.CX P.δcnt P.ε₀ h T (childWindow h V y) l)
        (rootError M.nu M.gamma (sigmaBar M) (childWindow h V y) l P.s₀ rs) P.CX
        (radiusProfile P.Ct p M.gamma rs) (P.D - 3 * P.N) P.aStar (ENNReal.ofReal (8 * p)) Y
        (ENNReal.ofReal Θ)) →
    ∫⁻ ω, Y ω ^ p * w ω ∂completedLaw M ≤ ENNReal.ofReal (C * Θ) ^ p

/-- **The moment bounds at the root of a family of classes of weights, at the choice `P`** (AZ,
Definition 14.1(a)). The index `t` of the family has the role of the number `C₁` of the source: the
constant `C` and the threshold `γ₀` may depend on it, and `c₀` does not. For one class take
`Λ = Unit`; the family of the classes of all `C₁`-weights is `boundedWeights P cstar`. -/
@[expose] def RootMomentsAt {Λ : Type*} (𝒲 : Λ → WeightClass d κ) (cstar : ℝ)
    (P : ExpansionParams) : Prop :=
  ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ t : Λ, ∃ C : ℝ, 1 ≤ C ∧
  ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
  ∀ γ p : ℝ, (γ, p) ∈ pressureRange κ c γ₀ →
  ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
  ∀ (n : ℤ) (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ) (z : Fin d → ℤ),
  ∀ w ∈ 𝒲 t M p n r b z, RootBound P cstar M p n r b z w C

/-- **The moment bounds at the children of a family of classes of weights, at the choice `P`** (AZ,
Definition 14.1(a), with `c_♯ = l`), for the windows of the scales `m_b`, `b ≥ 1`. The constants
depend on the index `t` as in `RootMomentsAt`. -/
@[expose] def ChildMomentsAt {Λ : Type*} (𝒲 : Λ → WeightClass d κ) (cstar : ℝ)
    (P : ExpansionParams) : Prop :=
  ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ t : Λ, ∃ C : ℝ, 1 ≤ C ∧
  ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
  ∀ γ p : ℝ, (γ, p) ∈ pressureRange κ c γ₀ →
  ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
  ∀ (n : ℤ) (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), 1 ≤ b → ∀ z : Fin d → ℤ,
  ∀ w ∈ 𝒲 t M p n r b z, ChildBound P cstar M p n r b z w C

/-- **The class of all `C₁`-weights** of Definition 14.1(a) at the choice `P`: the variables
`w ≥ 0` measurable for `𝓕_{≤l}` in the closed window `V = 3^n z + □_l`, `l = m_b`, with mean one and
the two moment bounds with the constant `C₁`, the second one if `b ≥ 1`. -/
@[expose] def boundedWeights (P : ExpansionParams) (cstar C₁ : ℝ) : WeightClass d κ :=
  fun M p n r b z ↦
  {w | Measurable[sigmaLE M (residueScale n (blockLength κ M.gamma) r b)
      (closure (cube (latticePt n z) (residueScale n (blockLength κ M.gamma) r b)))] w ∧
    ∫⁻ ω, w ω ∂M.P.toMeasure = 1 ∧ RootBound P cstar M p n r b z w C₁ ∧
    (1 ≤ b → ChildBound P cstar M p n r b z w C₁)}

/-- The classes of all `C₁`-weights at `P`, `C₁ ≥ 1`, have the bounds at the root. -/
theorem boundedWeights_rootMomentsAt (P : ExpansionParams) (cstar : ℝ) :
    RootMomentsAt (fun C₁ : Set.Ici (1 : ℝ) ↦ boundedWeights (d := d) (κ := κ) P cstar C₁)
      cstar P :=
  ⟨1, ⟨one_pos, le_rfl⟩, fun C₁ ↦ ⟨C₁, C₁.2, fun _ _ ↦ ⟨1 / 256, ⟨by norm_num, le_rfl⟩,
    fun _ _ _ _ _ _ _ _ _ _ _ hw ↦ hw.2.2.1⟩⟩⟩

/-- The classes of all `C₁`-weights at `P`, `C₁ ≥ 1`, have the bounds at the children. -/
theorem boundedWeights_childMomentsAt (P : ExpansionParams) (cstar : ℝ) :
    ChildMomentsAt (fun C₁ : Set.Ici (1 : ℝ) ↦ boundedWeights (d := d) (κ := κ) P cstar C₁)
      cstar P :=
  ⟨1, ⟨one_pos, le_rfl⟩, fun C₁ ↦ ⟨C₁, C₁.2, fun _ _ ↦ ⟨1 / 256, ⟨by norm_num, le_rfl⟩,
    fun _ _ _ _ _ _ _ _ _ hb _ _ hw ↦ hw.2.2.2 hb⟩⟩⟩

/-! ### Every choice -/

/-- `Q` holds at every choice of the parameters, taken in the order of Theorem `t.wt.moments`. -/
@[expose] def EveryChoice (κ : ℝ) (Q : ExpansionParams → Prop) : Prop :=
  ∃ cb : ℝ, cb ∈ Set.Ioc 0 1 ∧ ∀ cT ∈ Set.Ioc (0 : ℝ) cb,
  ∀ ε₀ δcnt CX : ℝ, ε₀ ∈ Set.Ioc 0 (1 / 4) → δcnt ∈ Set.Ioc 0 1 → 1 ≤ CX →
  ∀ (Nstar aStar : ℕ) (s₀ : ℝ), 1 ≤ Nstar → s₀ ∈ Set.Ioc 0 (1 / 32) →
  ∃ E₀ : ℝ, ∀ (Estar : ℝ) (N D : ℕ), E₀ ≤ Estar →
    Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
    max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
    2 ^ 12 * N ≤ D →
  ∃ Cfr : ℝ, 1 ≤ Cfr ∧ ∀ Ct : ℝ, Cfr ≤ Ct →
    Q { cT, ε₀, δcnt, CX, s₀, Estar, Ct, Nstar, aStar, N, D }

/-- The family has the moment bounds at the root at every choice of the parameters. The constants
may depend on the choice. The weights of the cell vectors and those of the increments have this
property. -/
@[expose] def RootMoments {Λ : Type*} (𝒲 : Λ → WeightClass d κ) (cstar : ℝ) : Prop :=
  EveryChoice κ (RootMomentsAt 𝒲 cstar)

/-- The family has the moment bounds at the children at every choice of the parameters. -/
@[expose] def ChildMoments {Λ : Type*} (𝒲 : Λ → WeightClass d κ) (cstar : ℝ) : Prop :=
  EveryChoice κ (ChildMomentsAt 𝒲 cstar)

/-! ### The filter of choices -/

/-- The choices for the span `Nstar` of the roots. A set belongs to the filter if it contains every
choice made in the order of Appendix A: `c_T` small; constants `ε₀`, `δ_cnt`, `C_X` of Lemma
`l.pre.regularity`; `s₀ < min{1/32, s_f/8}`, `s_f = (128 N_*)⁻¹`; `E_*` large; `N` with its two
inequalities; `D ≥ 2¹² N + m`; `C_𝔱` large. The rate is `a_* = 32`. -/
@[expose] def choices (d : ℕ) [NeZero d] (cstar κ : ℝ) (Nstar : ℕ) : Filter ExpansionParams where
  sets := {S | ∃ cb : ℝ, cb ∈ Set.Ioc 0 1 ∧ ∀ cT ∈ Set.Ioc (0 : ℝ) cb,
    ∀ ε₀ δcnt CX : ℝ, ε₀ ∈ Set.Ioc 0 (1 / 4) → δcnt ∈ Set.Ioc 0 1 → 1 ≤ CX →
      Prelim.IsRegularityTriple d cstar ε₀ δcnt CX →
    ∀ s₀ : ℝ, 0 < s₀ → s₀ < min (1 / 32) ((128 * (Nstar : ℝ))⁻¹ / 8) →
    ∃ (E₀ : ℝ) (m : ℕ), ∀ (Estar : ℝ) (N D : ℕ), E₀ ≤ Estar →
      Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
      max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
      2 ^ 12 * N + m ≤ D →
    ∃ Cfr : ℝ, 1 ≤ Cfr ∧ ∀ Ct : ℝ, Cfr ≤ Ct →
      { cT, ε₀, δcnt, CX, s₀, Estar, Ct, Nstar, aStar := 32, N, D } ∈ S}
  univ_sets := ⟨1, ⟨one_pos, le_rfl⟩, fun _ _ _ _ _ _ _ _ _ _ _ _ ↦
    ⟨0, 0, fun _ _ _ _ _ _ _ ↦ ⟨1, le_rfl, fun _ _ ↦ Set.mem_univ _⟩⟩⟩
  sets_of_superset := by
    rintro S S' ⟨cb, hcb, H⟩ hS
    refine ⟨cb, hcb, fun cT hcT ε₀ δcnt CX hε hδ hCX hreg s₀ hs hs' ↦ ?_⟩
    obtain ⟨E₀, m, H⟩ := H cT hcT ε₀ δcnt CX hε hδ hCX hreg s₀ hs hs'
    exact ⟨E₀, m, fun Estar N D hE h1 h2 hD ↦ (H Estar N D hE h1 h2 hD).imp fun _ h ↦
      ⟨h.1, fun Ct hCt ↦ hS (h.2 Ct hCt)⟩⟩
  inter_sets := by
    rintro S S' ⟨cb, hcb, H⟩ ⟨cb', hcb', H'⟩
    refine ⟨min cb cb', ⟨lt_min hcb.1 hcb'.1, (min_le_left _ _).trans hcb.2⟩,
      fun cT hcT ε₀ δcnt CX hε hδ hCX hreg s₀ hs hs' ↦ ?_⟩
    obtain ⟨E₀, m, H⟩ := H cT ⟨hcT.1, hcT.2.trans (min_le_left _ _)⟩ ε₀ δcnt CX hε hδ hCX hreg s₀
      hs hs'
    obtain ⟨E₀', m', H'⟩ := H' cT ⟨hcT.1, hcT.2.trans (min_le_right _ _)⟩ ε₀ δcnt CX hε hδ hCX hreg
      s₀ hs hs'
    refine ⟨max E₀ E₀', max m m', fun Estar N D hE h1 h2 hD ↦ ?_⟩
    obtain ⟨C, hC, H⟩ := H Estar N D ((le_max_left _ _).trans hE) h1 h2
      ((Nat.add_le_add_left (le_max_left _ _) _).trans hD)
    obtain ⟨C', -, H'⟩ := H' Estar N D ((le_max_right _ _).trans hE) h1 h2
      ((Nat.add_le_add_left (le_max_right _ _) _).trans hD)
    exact ⟨max C C', hC.trans (le_max_left _ _), fun Ct hCt ↦
      ⟨H Ct ((le_max_left _ _).trans hCt), H' Ct ((le_max_right _ _).trans hCt)⟩⟩

/-- The explicit conditions of Section 8 and Appendix A on the choice `P`, for the span `Nstar`. The
other conditions compare `c_T`, `E_*`, `D - 2¹² N` and `C_𝔱` with constants which depend on the
parameters chosen before them; they are part of the filter `choices`. -/
structure ExpansionParams.IsAdmissible (P : ExpansionParams) (d : ℕ) [NeZero d] (cstar κ : ℝ)
    (Nstar : ℕ) : Prop where
  cT_mem : P.cT ∈ Set.Ioc (0 : ℝ) 1
  ε₀_mem : P.ε₀ ∈ Set.Ioc (0 : ℝ) (1 / 4)
  δcnt_mem : P.δcnt ∈ Set.Ioc (0 : ℝ) 1
  one_le_CX : 1 ≤ P.CX
  regularity : Prelim.IsRegularityTriple d cstar P.ε₀ P.δcnt P.CX
  Nstar_eq : P.Nstar = Nstar
  aStar_eq : P.aStar = 32
  s₀_pos : 0 < P.s₀
  s₀_lt : P.s₀ < min (1 / 32) ((128 * (Nstar : ℝ))⁻¹ / 8)
  lt_N_mul : P.Estar + max 1 (20 * Real.log 3 / κ) < P.N * P.s₀ * Real.log 3
  lt_N : max (P.Estar * κ / Real.log 3 + 20) (P.Estar / Real.log 3 + 2) < (P.N : ℝ) / 4
  N_le_D : 2 ^ 12 * P.N ≤ P.D
  one_le_Ct : 1 ≤ P.Ct

/-- The choices of the filter satisfy the conditions of Section 8. -/
theorem eventually_isAdmissible (cstar κ : ℝ) (Nstar : ℕ) :
    ∀ᶠ P in choices d cstar κ Nstar, P.IsAdmissible d cstar κ Nstar :=
  ⟨1, ⟨one_pos, le_rfl⟩, fun _ hcT _ _ _ hε hδ hCX hreg _ hs hs' ↦ ⟨0, 0,
    fun _ _ _ _ h1 h2 hD ↦ ⟨1, le_rfl, fun _ hCt ↦
      ⟨hcT, hε, hδ, hCX, hreg, rfl, rfl, hs, hs', h1, h2, hD, hCt⟩⟩⟩⟩

/-- There are choices: the filter is proper. -/
theorem choices_neBot (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar) (κ : ℝ) {Nstar : ℕ}
    (hN : 1 ≤ Nstar) : (choices d cstar κ Nstar).NeBot := by
  refine ⟨fun hbot ↦ ?_⟩
  obtain ⟨cb, hcb, H⟩ : ∅ ∈ choices d cstar κ Nstar := hbot ▸ Filter.mem_bot
  obtain ⟨ε₀, δcnt, CX, hε, hδ, hCX, hreg⟩ := Prelim.exists_isRegularityTriple d hd hcstar
  have hNpos : (0 : ℝ) < Nstar := Nat.cast_pos.2 hN
  have hmin : 0 < min (1 / 32) ((128 * (Nstar : ℝ))⁻¹ / 8) := lt_min (by norm_num) (by positivity)
  obtain ⟨s₀, hs, hs'⟩ := exists_between hmin
  obtain ⟨E₀, m, H⟩ := H cb ⟨hcb.1, le_rfl⟩ ε₀ δcnt CX hε hδ hCX hreg s₀ hs hs'
  have hlarge (t : ℝ) := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop t
  obtain ⟨N, hN₁, hN₂⟩ := ((hlarge ((E₀ + max 1 (20 * Real.log 3 / κ)) / (s₀ * Real.log 3))).and
    (hlarge (max (E₀ * κ / Real.log 3 + 20) (E₀ / Real.log 3 + 2) * 4))).exists
  rw [div_lt_iff₀ (mul_pos hs (Real.log_pos (by norm_num))), ← mul_assoc] at hN₁
  rw [← lt_div_iff₀ four_pos] at hN₂
  obtain ⟨C, -, H⟩ := H E₀ N _ le_rfl hN₁ hN₂ le_rfl
  exact H C le_rfl

/-- A property of the choices of the filter holds for an admissible choice. -/
theorem exists_isAdmissible_of_eventually (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar)
    {Nstar : ℕ} (hN : 1 ≤ Nstar) {Q : ExpansionParams → Prop}
    (h : ∀ᶠ P in choices d cstar κ Nstar, Q P) : ∃ P, P.IsAdmissible d cstar κ Nstar ∧ Q P :=
  have := choices_neBot hd hcstar κ hN
  ((eventually_isAdmissible cstar κ Nstar).and h).exists

/-- A property of every choice holds along the filter. -/
theorem EveryChoice.eventually {Q : ExpansionParams → Prop} (h : EveryChoice κ Q) (cstar : ℝ)
    {Nstar : ℕ} (hN : 1 ≤ Nstar) : ∀ᶠ P in choices d cstar κ Nstar, Q P := by
  obtain ⟨cb, hcb, H⟩ := h
  refine ⟨cb, hcb, fun cT hcT ε₀ δcnt CX hε hδ hCX _ s₀ hs hs' ↦ ?_⟩
  obtain ⟨E₀, H⟩ := H cT hcT ε₀ δcnt CX hε hδ hCX Nstar 32 s₀ hN
    ⟨hs, (hs'.trans_le (min_le_left _ _)).le⟩
  exact ⟨E₀, 0, H⟩

/-- **From one choice to every choice.** If a conclusion holds for the families with the bounds at
the choices of the filter, it holds for a family with the bounds at every choice. -/
theorem EveryChoice.exists_of_eventually (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar) {Nstar : ℕ}
    (hN : 1 ≤ Nstar) {Q : ExpansionParams → Prop} {R : Prop} (h : EveryChoice κ Q)
    (H : ∀ᶠ P in choices d cstar κ Nstar, Q P → R) : R :=
  have := choices_neBot hd hcstar κ hN
  (((h.eventually cstar hN).and H).exists).elim fun _ h ↦ h.2 h.1

end AnomalousScaling.LocalStability
