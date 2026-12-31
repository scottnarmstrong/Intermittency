module

public import AnomalousScaling.Prelim.RegAB.Exceptional
public import AnomalousScaling.Prelim.RegAB.Forcing
public import AnomalousScaling.Prelim.RegAB.Rigid
public import AnomalousScaling.Prelim.RegAB.PathCoefficients

/-!
# Localized oscillation along each path

Combines the good-row contraction, the bad-row count and the normalized
forcing sum to give the path estimate of AZ (05:366).
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions (ShellField)
open Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open scoped ENNReal

namespace AnomalousScaling.Prelim

variable {d : ℕ}

private theorem reg_size_components {σbar : ℤ → ℝ} {Cδ : ℝ} (hCδ : 1 ≤ Cδ)
    {l : ℤ} {W : Set (Vec d)} (u : Vec d → ℝ) (g : Vec d → Vec d)
    (hN : normalizedSize σbar Cδ l W u g ≠ ∞) :
    sizeDelta σbar l W g ≠ ∞ ∧ cubeOscillation W l u + (sizeDelta σbar l W g).toReal ≤
      (normalizedSize σbar Cδ l W u g).toReal := by
  have hc : 0 < Cδ := zero_lt_one.trans_le hCδ
  rw [normalizedSize, ENNReal.add_ne_top] at hN
  have hδ : sizeDelta σbar l W g ≠ ∞ := by
    intro ht
    have hh := hN.2
    rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne'] at hh
    exact hh rfl
  have ho : 0 ≤ cubeOscillation W l u := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  refine ⟨hδ, ?_⟩
  rw [normalizedSize, ENNReal.toReal_add hN.1 hN.2, ENNReal.toReal_mul, ENNReal.toReal_ofReal ho,
    ENNReal.toReal_ofReal hc.le]
  exact add_le_add_right (le_mul_of_one_le_left ENNReal.toReal_nonneg hCδ) _

open Classical in
private theorem reg_path_badRows_card [NeZero d] (ν : ℝ) (σbar : ℤ → ℝ) (T : Finset ℤ)
    (R : Mat d) (ω : ℤ → ShellField d) {l₀ n l₁ m : ℤ} {Z : Set (Vec d)} {ϑ : ℝ} {εj : ℤ → ℝ}
    (p : Fin d → ℤ)
    (hxZ : ((3 : ℝ) ^ (l₀ - 1) • fun i ↦ (p i : ℝ)) ∈ Z)
    (hX : badScaleCount ν σbar T R ω l₁ m Z ϑ εj ≠ ∞)
    (h₀n : l₀ ≤ n) (hnl : n ≤ l₁) {k : ℕ} (hk : 0 < k) {h : ℝ}
    (hh8 : 8 ≤ h) (hkh : (k : ℝ) ≤ h) (hϑ : ϑ ≤ 1)
    (hgap : ∀ s ∈ T, ∀ t ∈ T, s < t → h ≤ (t : ℝ) - s) :
    let x : Vec d := (3 : ℝ) ^ (l₀ - 1) • fun i ↦ (p i : ℝ)
    let bad j := εj j < pathError ν σbar T R ω x j m
    let move j := pathCentre T (j - (k : ℤ)) x ≠ pathCentre T j x
    let B := (Finset.Icc n l₁).filter (fun j ↦ bad j ∨ move j)
    (B.card : ℝ) + 1 ≤ (ϑ + k / h) * ((l₁ : ℝ) - l₀) +
      (badScaleCount ν σbar T R ω l₁ m Z ϑ εj).toReal + (2 * k + 2) := by
  intro x bad move B
  let L₀ := (l₁ : ℝ) - l₀
  let B₁ := (Finset.Icc l₀ l₁).filter bad
  let B₂ := (Finset.Icc l₀ l₁).filter move
  have h₁ : (B₁.card : ℝ) ≤ ϑ * (L₀ + 1) + (badScaleCount ν σbar T R ω l₁ m Z ϑ εj).toReal :=
    card_pathError_gt_le_badScaleCount ν σbar T R ω ϑ εj (h₀n.trans hnl) p hxZ hX
  have hhpos : 0 < h := lt_of_lt_of_le (by norm_num) hh8
  have h₂ : (B₂.card : ℝ) ≤ k * ((L₀ + k - 1) / h + 1) :=
    card_regularity_pathCentre_ne_le T x (h₀n.trans hnl) k hk hhpos hgap
  have hB' : B ⊆ B₁ ∪ B₂ := by
    intro j hj
    obtain ⟨hj, hr | hr⟩ := Finset.mem_filter.1 hj
    all_goals
      have hmem : j ∈ Finset.Icc l₀ l₁ :=
        Finset.mem_Icc.2 ⟨h₀n.trans (Finset.mem_Icc.1 hj).1, (Finset.mem_Icc.1 hj).2⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hmem, hr⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hmem, hr⟩)
  have hsum : (B.card : ℝ) ≤ B₁.card + B₂.card := by
    exact_mod_cast (Finset.card_le_card hB').trans (Finset.card_union_le ..)
  have h₂' : (B₂.card : ℝ) ≤ (k / h) * L₀ + 2 * k := by
    have hk1 : ((k : ℝ) - 1) / h ≤ 1 := (div_le_one₀ hhpos).2 (by linarith only [hkh])
    rw [show (L₀ + (k : ℝ) - 1) / h = L₀ / h + ((k : ℝ) - 1) / h by ring] at h₂
    rw [div_eq_mul_inv] at h₂ ⊢
    nlinarith only [h₂, mul_le_mul_of_nonneg_left hk1 (Nat.cast_nonneg k)]
  change (B.card : ℝ) + 1 ≤ (ϑ + k / h) * L₀ + _ + (2 * k + 2)
  nlinarith only [hsum, h₁, h₂', hϑ]

private theorem reg_path_exponent_bound {L F D X α ϑ s η E B : ℝ} {k : ℕ}
    (hL : 0 ≤ L) (hF : 0 ≤ F) (hD : 0 ≤ D) (hX : 0 ≤ X) (hα : 0 ≤ α)
    (hB : B + 1 ≤ (ϑ + s) * D + X + (2 * k + 2)) (hE : E ≤ η * (D + 1))
    (hϑ : L * ϑ ≤ α / 4) (hs : L * s ≤ α / 4) (hη : F * η ≤ α / 4) :
    L * (B + 1) + F * E ≤ (L * (2 * k + 3) + α) * (X + 1) + α * D := by
  have h1 := mul_le_mul_of_nonneg_left hB hL
  have h2 := mul_le_mul_of_nonneg_left hE hF
  have h3 := mul_le_mul_of_nonneg_right (add_le_add hϑ hs) hD
  have h4 := mul_le_mul_of_nonneg_right hη (show 0 ≤ D + 1 by linarith only [hD])
  calc
    _ ≤ L * ((ϑ + s) * D + X + (2 * k + 2)) + F * (η * (D + 1)) := add_le_add h1 h2
    _ = ((L * ϑ + L * s) * D + F * η * (D + 1)) + (L * X + L * (2 * k + 2)) := by ring
    _ ≤ ((α / 4 + α / 4) * D + α / 4 * (D + 1)) + (L * X + L * (2 * k + 2)) :=
      add_le_add_left (add_le_add h3 h4) _
    _ ≤ _ := by
      have hLX := mul_nonneg (show 0 ≤ L * (2 * (k : ℝ) + 2) by positivity) hX
      linarith only [hLX, hL, hα, mul_nonneg hα hD, mul_nonneg hα hX]

private theorem reg_pathConstants (k : ℕ) {α A F CK ε : ℝ}
    (hα : 0 < α) (hA : 1 ≤ A) (hF : 1 ≤ F) (hCK : 1 ≤ CK) (hε : 0 < ε) :
    let L := A * ((k : ℝ) + 1)
    ∃ (η ε₀ ϑ t₀ h₀ : ℝ), 0 < η ∧ η ≤ ε ∧
      ε₀ ∈ Set.Ioc 0 (1 / 4) ∧ ϑ ∈ Set.Ioc 0 1 ∧ t₀ ∈ Set.Ioc 0 1 ∧
      8 ≤ h₀ ∧ (k : ℝ) ≤ h₀ ∧ t₀ ≤ CK⁻¹ ∧ 3 * ε₀ + CK * t₀ ≤ η ∧
      A * F * η ≤ α / 4 ∧ L * ϑ ≤ α / 4 ∧ ∀ h ≥ h₀, L * (k / h) ≤ α / 4 := by
  intro L
  have hL : 0 < L := by dsimp [L]; positivity
  let η := min ε (α / (4 * A * F))
  let ε₀ := min (1 / 4) (η / 6)
  let t₀ := min 1 (min CK⁻¹ (η / (2 * CK)))
  let ϑ := min 1 (α / (4 * L))
  let h₀ := max 8 (max (k : ℝ) (4 * L * k / α))
  have hη : 0 < η := lt_min hε (by positivity)
  have hε₀ : ε₀ ∈ Set.Ioc 0 (1 / 4) := ⟨lt_min (by norm_num) (by positivity), min_le_left _ _⟩
  have ht₀ : t₀ ∈ Set.Ioc 0 1 := ⟨lt_min zero_lt_one (lt_min (by positivity) (by positivity)), min_le_left _ _⟩
  have hϑ : ϑ ∈ Set.Ioc 0 1 := ⟨lt_min zero_lt_one (by positivity), min_le_left _ _⟩
  refine ⟨η, ε₀, ϑ, t₀, h₀, hη, min_le_left _ _, hε₀, hϑ, ht₀, le_max_left _ _,
    (le_max_left (k : ℝ) _).trans (le_max_right 8 _), (min_le_right _ _).trans (min_le_left _ _),
    ?_, ?_, ?_, ?_⟩
  · have hh' : t₀ ≤ η / (2 * CK) := (min_le_right _ _).trans (min_le_right _ _)
    have h := (le_div_iff₀ (by positivity : 0 < 2 * CK)).1 hh'
    have hεη : ε₀ ≤ η / 6 := min_le_right _ _
    linarith only [h, hεη]
  · have h := (le_div_iff₀ (by positivity : 0 < 4 * A * F)).1 (min_le_right ε (α / (4 * A * F)))
    linarith only [h]
  · have h := (le_div_iff₀ (by positivity : 0 < 4 * L)).1 (min_le_right (1 : ℝ) (α / (4 * L)))
    linarith only [h]
  · intro h hh
    have h' : (4 * L * k / α) ≤ h :=
      ((le_max_right (k : ℝ) _).trans (le_max_right 8 _)).trans hh
    have hhpos : 0 < h := (by norm_num : (0 : ℝ) < 8).trans_le ((le_max_left _ _ : 8 ≤ h₀).trans hh)
    have hm := (div_le_iff₀ hα).1 h'
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hhpos).2 (by linarith only [hm])

/-- At each lattice point counted by `𝒳`, the oscillation grows by at most
`3^((l₁-l₀)/16)` from the top size, with a prefactor exponential in `𝒳+1`. -/
theorem exists_regularity_pathOscillation (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : 0 < cstar) :
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 4), ∃ (ε₀ ϑ t₀ h₀ CX C : ℝ),
      ε₀ ∈ Set.Ioc 0 (1 / 4) ∧ ϑ ∈ Set.Ioc 0 1 ∧ t₀ ∈ Set.Ioc 0 1 ∧
      8 ≤ h₀ ∧ 1 ≤ CX ∧ 1 ≤ C ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ (h : ℝ), h₀ ≤ h → ∀ T : Finset ℤ,
        (∀ s ∈ T, ∀ t ∈ T, s < t → h ≤ (t : ℝ) - s) →
      ∀ {l₀ n l₁ m : ℤ}, l₀ ≤ n → n ≤ l₁ → l₁ ≤ m →
      ∀ (R : Mat d), R ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ (z : Vec d) (p : Fin d → ℤ) (Z : Set (Vec d)) (ω : ℤ → ShellField d),
      let x : Vec d := (3 : ℝ) ^ (l₀ - 1) • fun i ↦ (p i : ℝ)
      let W := rotCube R z (l₁ + 1)
      let σbar : ℤ → ℝ := fun k ↦ Annealed.sigmaBar M k
      let X := badScaleCount M.nu σbar T R ω l₁ m Z ϑ (regularityThreshold T l₁ h ε₀)
      x ∈ Z → ‖x - z‖ < 2 / 3 * (3 : ℝ) ^ l₁ → X ≠ ∞ →
      ∀ (K : Vec d → Mat d), IsSkewW2Infty W K →
      skewSize (σbar m) m W K ≤ ENNReal.ofReal t₀ →
      ∀ (g : Vec d → Vec d), MemVectorL2 W g →
      ∀ (u : H1Function W),
        IsDivFormWeakSolutionOn (fun y ↦ coeffField M.nu m ω y + K y) W u g →
      ∀ (Cδ : ℝ), 1 ≤ Cδ →
      let N := normalizedSize σbar Cδ (l₁ + 1) W u.toFun g
      N ≠ ∞ →
      cubeOscillation (rotCube R (pathCentre T n x) n) n u.toFun ≤
        C * (Real.exp (CX * (X.toReal + 1)) * N.toReal) *
          (3 : ℝ) ^ (((l₁ : ℝ) - l₀) / 16) := by
  classical
  obtain ⟨_, _, hcomp⟩ := effectiveDiffusivity_comparisons d
  obtain ⟨γ₀, hγ₀, hcomp⟩ := hcomp cstar hcstar
  obtain ⟨k, ε, A, F, hk, hε, hA, hF, hit⟩ := exists_regularity_rotatedPathIteration d
  obtain ⟨CK, hCK, hpert⟩ := exists_regularity_pathError_add_skew d hd
  let α := Real.log 3 / 16
  let L := A * ((k : ℝ) + 1)
  let CX := L * (2 * k + 3) + α
  let q := (3 : ℝ) ^ (-(1 / 4 : ℝ))
  let P := (3 : ℝ) ^ (((d : ℝ) + 2) / 2)
  let C := max 1 (max P (F * (2 / (1 - q))))
  have hα : 0 < α := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hL : 0 < L := by dsimp [L]; positivity
  have hL1 : 1 ≤ L := by
    calc
      1 = (1 : ℝ) * 1 := by norm_num
      _ ≤ L := mul_le_mul hA (by linarith only [Nat.cast_nonneg (α := ℝ) k]) zero_le_one (by positivity)
  have hAF : 0 < A * F := by positivity
  obtain ⟨η, ε₀, ϑ, t₀, h₀, hη, hηε, hε₀, hϑ, ht₀, hh₀, hk₀, hK0, hKη, hAη, hLϑ, hLk⟩ :=
    reg_pathConstants k hα hA hF hCK hε.1
  have hCX : 1 ≤ CX := by
    calc
      1 = (1 : ℝ) * 1 := by norm_num
      _ ≤ L * (2 * k + 3) := mul_le_mul hL1 (by linarith only [Nat.cast_nonneg (α := ℝ) k]) zero_le_one hL.le
      _ ≤ CX := le_add_of_nonneg_right hα.le
  refine ⟨γ₀, hγ₀, ε₀, ϑ, t₀, h₀, CX, C, hε₀, hϑ, ht₀, hh₀, hCX,
    le_max_left _ _, ?_⟩
  intro γ M hM hγ h hh T hgap l₀ n l₁ m h₀n hnl hlm R hR z p Z ω x W σbar X hxZ hx hX K hK
    hsize g hg u hu Cδ hCδ N hN
  have hν : 0 < (M.nu : ℝ) := M.nu_pos
  have hγ4 : γ ≤ 1 / 4 := hγ.trans hγ₀.2
  have hσ (j : ℤ) : 0 < σbar j := (Annealed.sigmaBar M j).2
  have hratio (i j : ℤ) (hij : i ≤ j) :
      σbar j ≤ 2 * (3 : ℝ) ^ (γ * ((j : ℝ) - i)) * σbar i :=
    ((hcomp γ M hM).2 hγ i j hij).2.1
  let b : CoeffField d := fun y ↦ coeffField M.nu m ω y + K y
  let U := fun j ↦ rotCube R (pathCentre T j x) j
  have hW (j : ℤ) (hj : j ≤ l₁) : U j ⊆ W :=
    Set.image_mono (pathCube_subset_cube_succ T hx hj)
  have hb : IsUniformlyElliptic W b := regularity_cutoff_add_skew_elliptic hR z (l₁ + 1) hν m ω hK
  let J (j : ℤ) := volumeAverageMat (U j) (fun y ↦ coeffField M.nu m ω y - coeffField M.nu j ω y) +
    volumeAverageMat (U j) K
  let H (j : ℤ) := if j ≤ l₁ then J j else 0
  let e (j : ℤ) := homogErrorS (1 / 32) R (pathCentre T j x) j (fun y ↦ b y - H j) (σbar j)
  let εj := regularityThreshold T l₁ h ε₀
  let bad (j : ℤ) := εj j < pathError M.nu σbar T R ω x j m
  let move (j : ℤ) := pathCentre T (j - (k : ℤ)) x ≠ pathCentre T j x
  let B := (Finset.Icc n l₁).filter (fun j ↦ bad j ∨ move j)
  have hBS : B ⊆ Finset.Icc n l₁ := Finset.filter_subset _ _
  have hεj (j : ℤ) : εj j ≤ 3 / 2 * ε₀ :=
    regularityThreshold_le T l₁ j (hh₀.trans hh) hε₀.1.le hgap
  have hE (j : ℤ) (hj : j ≤ l₁) :
      matTranspose (H j) = -(H j) ∧ (¬ bad j → e j ≤ η) := by as_aux_lemma =>
    have hjm := hj.trans hlm
    have hp := hpert hR T x (hW j hj) hjm hν ω σbar hσ hK (hγ4.trans (by norm_num))
      (hratio j m hjm) ht₀.1.le hK0 hsize
    have hHJ : H j = J j := ite_eq_left hj
    refine ⟨by rw [hHJ]; exact hp.1, fun hj' ↦ ?_⟩
    have he : pathError M.nu σbar T R ω x j m ≤ 3 / 2 * ε₀ :=
      (le_of_not_gt hj').trans (hεj _)
    have he' : pathError M.nu σbar T R ω x j m ≤ 1 := he.trans (by linarith only [hε₀.2])
    have hs3 : Real.sqrt 3 ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    have he0 : 0 ≤ pathError M.nu σbar T R ω x j m := homogErrorS_nonneg (by norm_num) ..
    have hc := mul_le_mul hs3 he he0 (by norm_num)
    change homogErrorS (1 / 32) R (pathCentre T j x) j (fun y ↦ b y - H j) (σbar j) ≤ η
    rw [hHJ]
    exact (hp.2 he').trans (by linarith only [hc, hKη])
  have hH (j : ℤ) : matTranspose (H j) = -(H j) := by
    by_cases hj : j ≤ l₁
    · exact (hE j hj).1
    · have hh : H j = 0 := ite_eq_right hj
      rw [hh]
      change (0 : Mat d).transpose = -0
      rw [Matrix.transpose_zero, neg_zero]
  have hgE (j : ℤ) (hj : j ∈ Finset.Icc n l₁) (hjB : j ∉ B) :
      pathCentre T (j - (k : ℤ)) x = pathCentre T j x ∧ e j ≤ η := by as_aux_lemma =>
    have hp : ¬ (bad j ∨ move j) := fun hmem ↦ hjB (Finset.mem_filter.2 ⟨hj, hmem⟩)
    exact ⟨not_ne_iff.1 fun hm ↦ hp (Or.inr hm), (hE j (Finset.mem_Icc.1 hj).2).2
      (fun hb ↦ hp (Or.inl hb))⟩
  obtain ⟨hδ, hN'⟩ := reg_size_components (σbar := σbar) (l := l₁ + 1) (W := W) hCδ u.toFun g hN
  obtain ⟨hδU, hδSum⟩ := sum_sizeDelta_le_top_of_diffusivityRatio hσ hγ4 (n := n) (m := l₁)
    (l := l₁ + 1) (by omega) (W := W) U
    (fun j hj ↦ hW j (Finset.mem_Icc.1 hj).2)
    (fun j hj ↦ hratio j (l₁ + 1) ((Finset.mem_Icc.1 hj).2.trans (by omega))) g hδ
  have hout := hit R hR T x z (l₁ + 1) hnl hW b hb σbar hσ g hg u hu B hBS H hH hδU fun j hj hjB ↦
    ⟨(hgE j hj hjB).1, (hgE j hj hjB).2.trans hηε⟩
  -- Apply the count, then the budgets for the exponent and the forcing.
  let L₀ := (l₁ : ℝ) - l₀
  have hL₀ : 0 ≤ L₀ := sub_nonneg.2 (by exact_mod_cast h₀n.trans hnl)
  have hB : (B.card : ℝ) + 1 ≤ (ϑ + k / h) * L₀ + X.toReal + (2 * k + 2) :=
    reg_path_badRows_card M.nu σbar T R ω p hxZ hX h₀n hnl (by omega)
      (hh₀.trans hh)
      (hk₀.trans hh) hϑ.2 hgap
  have hS : ∑ j ∈ Finset.Icc n l₁, (if j ∈ B then 0 else e j) ≤ η * (L₀ + 1) := by as_aux_lemma =>
    have hpiece (j : ℤ) (hj : j ∈ Finset.Icc n l₁) : (if j ∈ B then 0 else e j) ≤ η := by
      split_ifs with h
      · exact hη.le
      · exact (hgE j hj h).2
    have h := Finset.sum_le_sum hpiece
    rw [Finset.sum_const, nsmul_eq_mul] at h
    have hc : ((Finset.Icc n l₁).card : ℝ) = (l₁ : ℝ) - n + 1 := by
      rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      push_cast
      ring
    rw [hc] at h
    have hs : (l₁ : ℝ) - n + 1 ≤ L₀ + 1 := by
      dsimp only [L₀]
      exact_mod_cast (by omega : l₁ - n + 1 ≤ l₁ - l₀ + 1)
    exact h.trans (by nlinarith only [mul_le_mul_of_nonneg_left hs hη.le])
  have hexp : L * ((B.card : ℝ) + 1) + A * F * ∑ j ∈ Finset.Icc n l₁, (if j ∈ B then 0 else e j) ≤
      CX * (X.toReal + 1) + α * L₀ := by
    exact reg_path_exponent_bound hL.le hAF.le hL₀ ENNReal.toReal_nonneg hα.le
      hB hS hLϑ (hLk h hh) hAη
  have hO : cubeOscillation (U l₁) l₁ u.toFun ≤ P * cubeOscillation W (l₁ + 1) u.toFun := by as_aux_lemma =>
    have h := cubeOscillation_le_of_subset hR hR (hW l₁ le_rfl) u.memL2
    convert h using 3
    push_cast
    ring
  have hstart : cubeOscillation (U l₁) l₁ u.toFun + F * ∑ j ∈ Finset.Icc n l₁,
      (sizeDelta σbar j (U j) g).toReal ≤ C * N.toReal := by as_aux_lemma =>
    have hOc : 0 ≤ cubeOscillation W (l₁ + 1) u.toFun :=
      mul_nonneg (by positivity) (Real.sqrt_nonneg _)
    have hδ' := mul_le_mul_of_nonneg_left hδSum (by positivity : 0 ≤ F)
    have hPC : P ≤ C := (le_max_left P (F * (2 / (1 - q)))).trans (le_max_right 1 _)
    have hFC : F * (2 / (1 - q)) ≤ C := (le_max_right P (F * (2 / (1 - q)))).trans
      (le_max_right 1 _)
    have hO' := hO.trans (mul_le_mul_of_nonneg_right hPC hOc)
    have hf' : F * (2 / (1 - q) * (sizeDelta σbar (l₁ + 1) W g).toReal) ≤
        C * (sizeDelta σbar (l₁ + 1) W g).toReal := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hFC ENNReal.toReal_nonneg
    exact (add_le_add hO' (hδ'.trans hf')).trans (by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left hN' (by dsimp [C]; positivity))
  have hfinish := hout.trans (mul_le_mul (Real.exp_le_exp.mpr hexp) hstart
    (add_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)))
    (Real.exp_pos _).le)
  refine hfinish.trans_eq ?_
  rw [Real.exp_add]
  have heq : Real.exp (α * L₀) = (3 : ℝ) ^ (((l₁ : ℝ) - l₀) / 16) := by
    rw [Real.rpow_def_of_pos three_pos]
    congr 1
    dsimp [α, L₀]
    ring
  rw [heq]
  ring

end AnomalousScaling.Prelim
