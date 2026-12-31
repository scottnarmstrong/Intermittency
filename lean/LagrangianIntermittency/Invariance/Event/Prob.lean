module

public import LagrangianIntermittency.Invariance.Event.Defs
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
import LagrangianIntermittency.ABK5.Package.Carrier
import LagrangianIntermittency.ABK5.QTail.Tail
import LagrangianIntermittency.Frozen.exit_estimate
import LagrangianIntermittency.Invariance.Parameters.Count
import LagrangianIntermittency.Invariance.Parameters.Tail
import LagrangianIntermittency.Invariance.Parameters.Thresholds
import LagrangianIntermittency.Process.Negate.Sample
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli

/-!
# Proposition 4.6, Step 1: the probability of the event `𝒢(y)`

`sections/10-clt.tex:68-71`: `ℙ[𝒢(y)ᶜ] ≤ exp(−c γ^{−1/3} |log γ|^{−6})`. The complement is covered
by a null set (`Ω_♮`, the a.s. clause of `exit_estimate`(b) at finitely many cases), the four events
`±ω ∉ Q(U_j, γ^{1/3})` (`llqtail_package`, `llqtail_neg`) and the events `{Ξ > 3}` at `2
+ |𝒵₁| + |𝒵₂| ≤ (2 + 2·31^d) γ^{−d/12}` points (`e.exit.threshold` at `s = 3`); the constants are
absorbed by `ltpar_Gc_bound`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section5.Support
open AnomalousScaling SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Invariance

/-- The complement of `𝒢(y)` is covered by the failure events: `Ω_♮`, the events `±ω ∉ Q(U_j)` and
the exit events at the listed cases. -/
private theorem llclt1_compl_subset {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (M : ABKModel d) (Cex cex CregX CAX ε₀ Creg CA splus : ℝ) (m n : ℤ) (y : Vec d) (K : ℤ)
    (hK : ltpar_K γ (m - n) = K) (Z₁ Z₂ : Finset (Vec d))
    (hZ₁ : ∀ z, z ∈ llclt1_centers y (n + K + 1) (n - ltpar_dn1 γ) → z ∈ Z₁)
    (hZ₂ : ∀ z, z ∈ llclt1_centers y (n + K) (n - ltpar_dn2 γ K) → z ∈ Z₂)
    (Q E : ℤ → Set (ℤ → ShellField d))
    (hQ : ∀ l, Q l = llclt1_qSet M Creg CA l y (γ ^ (1 / 3 : ℝ)))
    (hE : ∀ l, E l = llclt1_exitSet hd hγ M Cex cex CregX CAX ε₀ m (n + ltpar_k0 splus) l y)
    (F₁ F₂ : Vec d → Set (ℤ → ShellField d))
    (hF₁ : ∀ z, F₁ z = llclt1_exitSet hd hγ M Cex cex CregX CAX ε₀ m
      (n - ltpar_dn1 γ) (n - ltpar_dn1 γ) z)
    (hF₂ : ∀ z, F₂ z = llclt1_exitSet hd hγ M Cex cex CregX CAX ε₀ m
      (n - ltpar_dn2 γ K) (n - ltpar_dn2 γ K) z) :
    (llclt1_event hd hγ M Cex cex CregX CAX ε₀ Creg CA splus m n y)ᶜ ⊆
      (OmegaReg d γ)ᶜ ∪
        (((Q (n + K))ᶜ ∪ ShellField.negateSequence ⁻¹' (Q (n + K))ᶜ) ∪
          ((Q (n + K + 1))ᶜ ∪ ShellField.negateSequence ⁻¹' (Q (n + K + 1))ᶜ)) ∪
        ((E (n + K))ᶜ ∪ (E (n + K + 1))ᶜ) ∪ (⋃ z ∈ Z₁, (F₁ z)ᶜ) ∪ ⋃ z ∈ Z₂, (F₂ z)ᶜ := by
  rw [Set.compl_subset_comm]
  intro ω hω
  simp only [Set.compl_union, Set.compl_iUnion, Set.mem_inter_iff, Set.mem_iInter,
    Set.preimage_compl, compl_compl, Set.mem_preimage] at hω
  obtain ⟨⟨⟨⟨h0, ⟨q0, q0'⟩, q1, q1'⟩, x0, x1⟩, z1⟩, z2⟩ := hω
  rw [hQ] at q0 q0' q1 q1'
  rw [hE] at x0 x1
  subst hK
  have hj : ∀ j : ℕ, j ≤ 1 → ∀ P : ℤ → Prop, P (n + ltpar_K γ (m - n)) →
      P (n + ltpar_K γ (m - n) + 1) → P (n + ltpar_K γ (m - n) + j) := by
    intro j hj P h0 h1
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · rwa [Nat.cast_zero, add_zero]
    · rwa [Nat.cast_one]
  refine ⟨fun ω' hω' ↦ ?_, fun j hj1 ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rcases Set.mem_insert_iff.1 hω' with h | h
    · rw [h]
      exact ⟨h0, fun j hj1 ↦
        hj j hj1 (fun l ↦ ω ∈ llclt1_qSet M Creg CA l y (γ ^ (1 / 3 : ℝ))) q0 q1⟩
    · rw [Set.mem_singleton_iff.1 h]
      exact ⟨Process.ljnegs_mem_omegaReg h0, fun j hj1 ↦ hj j hj1
        (fun l ↦ ShellField.negateSequence ω ∈ llclt1_qSet M Creg CA l y (γ ^ (1 / 3 : ℝ))) q0' q1'⟩
  · exact hj j hj1 (fun l ↦ ω ∈ llclt1_exitSet hd hγ M Cex cex CregX CAX ε₀ m
      (n + ltpar_k0 splus) l y) x0 x1
  · rw [← hF₁]
    exact z1 z (hZ₁ z hz)
  · rw [← hF₂]
    exact z2 z (hZ₂ z hz)

/-- **Step 1 of Proposition 4.6** (`10:47–71`). `C_ex, c_ex` depend on `d` only; the constants
`CregX, CAX, ε₀` of `Ξ` and the least regularity constant `Creg₀` of `Q` depend on `d, c*`. For
`s₊`, every `Creg ≥ Creg₀` and every threshold constant `CA > 0` of `Q` there are `γ₂, c, K₀` such
that for `γ ≤ γ₂`, `m ≥ n + 2K₀ + 8` and every `y` the event `𝒢(y)` fails with probability at most
`exp(−c γ^{−1/3} |log γ|^{−6})`. The threshold `γ₂` makes `γ^{1/3}` admissible in the tail of `Q`
and `k₀ ≤ K`; for the other inequalities of (e.clt.thresholds) one intersects `γ₂,
K₀` with those of `ltpar_exists_thresholds`. -/
theorem llclt1_exists_event (d : ℕ) (hd : 2 ≤ d) :
    ∃ Cex cex : ℝ, 1 ≤ Cex ∧ 0 < cex ∧ cex ≤ 1 ∧
    ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
    ∃ CregX CAX ε₀ Creg0 : ℝ, 0 < Creg0 ∧
    ∀ splus : ℝ, 0 < splus → ∀ Creg : ℝ, Creg0 ≤ Creg → ∀ CA : ℝ, 0 < CA →
    ∃ γ₂ c : ℝ, ∃ K₀ : ℕ, 0 < γ₂ ∧ γ₂ ≤ 1 / 32 ∧ 0 < c ∧ 1 ≤ K₀ ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ₂ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n m : ℤ, n + (2 * K₀ + 8 : ℕ) ≤ m → ∀ y : Vec d,
      M.P.toMeasure (llclt1_event hd hγ M Cex cex CregX CAX ε₀ Creg CA splus m n y)ᶜ ≤
        ENNReal.ofReal (Real.exp (-(c * γ ^ (-(1 / 3 : ℝ)) / |Real.log γ| ^ 6))) := by
  obtain ⟨Cex, cex, hCex, hcex, hcex1, hexit⟩ := LagrangianIntermittency.exit_estimate d hd
  refine ⟨Cex, cex, hCex, hcex, hcex1, fun cstar hcstar ↦ ?_⟩
  obtain ⟨C, ε₀, γX, CregX, CAX, hC, -, -, hγX, -, hE⟩ := hexit cstar hcstar
  obtain ⟨gQ, Creg0, hgQ, hCreg0, hQ⟩ := llqtail_package d hd cstar hcstar.1
  refine ⟨CregX, CAX, ε₀, Creg0, hCreg0, fun splus hsp Creg hCreg CA hCA ↦ ?_⟩
  obtain ⟨Cfl, cQ, -, hcQ, hQ'⟩ := hQ Creg hCreg CA hCA
  obtain ⟨γa, K₀, hγa, hγale, -, hK₀, hth⟩ :=
    ltpar_exists_thresholds (γ₁ := min γX (min gQ (1 / 32))) (sp := splus)
      (lt_min hγX (lt_min hgQ (by norm_num))) hsp Cfl C Cex 0
  obtain ⟨γb, hγb, hGc⟩ := ltpar_Gc_bound d (C₂ := 2 * (2 + 2 * 31 ^ d)) hcQ (by positivity)
    (one_pos.trans_le hC)
  have hγa32 : γa ≤ 1 / 32 := hγale.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨min γa γb, cQ / 2, K₀, lt_min hγa hγb, (min_le_left _ _).trans hγa32, half_pos hcQ, hK₀,
    fun γ hγ hγ2 M hM hrot n m hnm y ↦ ?_⟩
  have hγa' : γ ≤ γa := hγ2.trans (min_le_left _ _)
  have hγ1 : γ < 1 := hγ.2.trans_lt (by norm_num)
  obtain ⟨⟨e1, e1b⟩, -, -, -, -, e6, e7⟩ := hth γ hγ.1 hγa'
  obtain ⟨hMγ, hcs⟩ := liabk5_isShellModel hM
  set K := ltpar_K γ (m - n) with hKdef
  have hr : 2 * (K₀ : ℤ) + 8 ≤ m - n := by push_cast at hnm; omega
  have hK : (K₀ : ℤ) ≤ K := ltpar_K_ge e6 hr
  have hk0 : (ltpar_k0 splus : ℤ) ≤ K := by
    have h : (1 : ℝ) < 9 ^ (K - ltpar_k0 splus) :=
      lt_of_lt_of_le (by linarith only [hCex]) (e7 K hK).1
    rw [one_lt_zpow_iff_right₀ (by norm_num)] at h
    omega
  have hKm : K + 1 ≤ m - n - 3 := ltpar_K_add_one_le (by omega)
  have hK0 : 0 ≤ K := (Int.natCast_nonneg _).trans hK
  -- the elementary tail of `Ξ` and the a.s. exit bound
  set e : ℝ := Real.exp (-(3 / (C * γ * |Real.log γ| ^ 6))) with he
  have hX := hE γ hγ (hγa'.trans (hγale.trans (min_le_left _ _))) M hM hrot
  have hcase : ∀ n' i : ℤ, n' + 2 ≤ m → n' ≤ i → ∀ z : Vec d,
      M.P.toMeasure (llclt1_exitSet hd hγ M Cex cex CregX CAX ε₀ m n' i z)ᶜ ≤
        ENNReal.ofReal (2 * e) := by
    intro n' i hn' hi z
    have htail := (hX.1 i z).2.2.2.1 3 le_rfl
    have has := ae_iff.1 (hX.2 m n' hn' i hi z)
    refine (measure_mono (t := {ω | 3 < exitThreshold M CregX CAX ε₀ i z ω} ∪ _)
      fun ω hω ↦ ?_).trans ((measure_union_le _ _).trans (by rw [has, add_zero]; exact htail))
    by_contra h
    rw [Set.mem_union, not_or] at h
    exact hω ⟨not_lt.1 h.1, not_not.1 h.2⟩
  -- the points
  set Z₁ := (llclt1_centers_finite y (n + K + 1) (n - ltpar_dn1 γ)).toFinset with hZ₁
  set Z₂ := (llclt1_centers_finite y (n + K) (n - ltpar_dn2 γ K)).toFinset with hZ₂
  have hcard₁ : (Z₁.card : ℝ) ≤ 31 ^ d * γ ^ (-(d / 12 : ℝ)) := by
    rw [← Set.ncard_eq_toFinset_card _ (llclt1_centers_finite _ _ _)]
    exact ltpar_count_le (b := 1 / 240) hγ.1 hγ1 le_rfl (m - n) y n (i := 1) le_rfl
      (ltpar_three_pow_dn1_le hγ.1 hγ1.le)
  have hcard₂ : (Z₂.card : ℝ) ≤ 31 ^ d * γ ^ (-(d / 12 : ℝ)) := by
    rw [← Set.ncard_eq_toFinset_card _ (llclt1_centers_finite _ _ _)]
    have h := ltpar_count_le (b := 1 / 2000) hγ.1 hγ1 (by norm_num) (m - n) y n (i := 0)
      zero_le_one (ltpar_three_pow_dn2_le hγ.1 hγ1.le hK0)
    rw [Nat.cast_zero, add_zero] at h
    exact h
  have hZ : ∀ (Z : Finset (Vec d)) (h : ℤ), h ≤ n →
      M.P.toMeasure (⋃ z ∈ Z, (llclt1_exitSet hd hγ M Cex cex CregX CAX ε₀ m h h z)ᶜ) ≤
        Z.card * ENNReal.ofReal (2 * e) := by
    intro Z h hh
    refine (measure_biUnion_finset_le _ _).trans ?_
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun z _ ↦ hcase h h (by omega) le_rfl z
  -- the events `Q`
  set q : ℝ := Real.exp (-(cQ * (γ ^ (-(1 / 3 : ℝ)) * |Real.log γ| ^ (-6 : ℤ)))) with hq
  have hg : M.gamma ≤ gQ :=
    hMγ.trans_le (hγa'.trans (hγale.trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hep : γ ^ (1 / 3 : ℝ) ∈
      Set.Icc (Cfl * Real.sqrt M.gamma * Real.rpow |Real.log M.gamma| (7 / 2)) (1 / 4) := by
    rw [hMγ]
    exact ⟨e1, e1b⟩
  have hrate : cQ * (γ ^ (1 / 3 : ℝ)) ^ (2 : ℕ) * M.gamma⁻¹ * |Real.log M.gamma| ^ (-6 : ℤ) =
      cQ * (γ ^ (-(1 / 3 : ℝ)) * |Real.log γ| ^ (-6 : ℤ)) := by
    have h : (γ ^ (1 / 3 : ℝ)) ^ (2 : ℕ) * γ⁻¹ = γ ^ (-(1 / 3 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hγ.1.le, ← Real.rpow_neg_one,
        ← Real.rpow_add hγ.1]
      norm_num
    rw [hMγ, ← h]
    ring
  have hlaw : ∀ S : Set (ℤ → ShellField d), M.P.toMeasure S =
      (Cutoff.cutoffSampleLaw M).toMeasure (Subtype.val ⁻¹' S) := fun S ↦ by
    rw [← Cutoff.map_cutoffSampleLaw_val M]
    exact (MeasurableEmbedding.subtype_coe (Cutoff.measurableSet_lowerTailGoodSet d)).map_apply _ _
  have hQplus : ∀ l : ℤ,
      M.P.toMeasure (llclt1_qSet M Creg CA l y (γ ^ (1 / 3 : ℝ)))ᶜ ≤ ENNReal.ofReal (2 * q) := by
    intro l
    have h := hQ' M hcs hg _ hep l y
    rw [hrate] at h
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, hlaw]
    refine (measure_mono fun ω hω hmem ↦ ?_).trans h
    exact hω ⟨ω.2, hmem⟩
  have hQminus : ∀ l : ℤ, M.P.toMeasure
      (ShellField.negateSequence ⁻¹' (llclt1_qSet M Creg CA l y (γ ^ (1 / 3 : ℝ)))ᶜ) ≤
        ENNReal.ofReal (2 * q) := by
    intro l
    have h := hQ' M hcs hg _ hep l y
    rw [hrate] at h
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, hlaw]
    refine (measure_mono (t := {ω | Cutoff.negateCutoffSample ω ∉
      qEvent M Creg CA l y (γ ^ (1 / 3 : ℝ))}) fun ω hω hmem ↦ ?_).trans
        ((llqtail_neg M Creg CA l y _).le.trans h)
    exact hω ⟨(Cutoff.negateCutoffSample ω).2, hmem⟩
  -- `Ω_♮`
  have hreg : M.P.toMeasure (OmegaReg d γ)ᶜ = 0 := by
    have hP : ShellLaw d γ cstar M.P := by
      subst hMγ
      exact ⟨M.shellPrefix, M.J1, M.J2, M.J3, M.J4, hcs⟩
    exact (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet γ)).2
      (Model.omegaReg_measure_eq_one M.P hP)
  -- the cover of the complement
  set Qbad : ℤ → Set (ℤ → ShellField d) := fun l ↦
    (llclt1_qSet M Creg CA l y (γ ^ (1 / 3 : ℝ)))ᶜ ∪
      ShellField.negateSequence ⁻¹' (llclt1_qSet M Creg CA l y (γ ^ (1 / 3 : ℝ)))ᶜ with hQbad
  set Ebad : ℤ → Set (ℤ → ShellField d) := fun i ↦
    (llclt1_exitSet hd hγ M Cex cex CregX CAX ε₀ m (n + ltpar_k0 splus) i y)ᶜ with hEbad
  have hcover : (llclt1_event hd hγ M Cex cex CregX CAX ε₀ Creg CA splus m n y)ᶜ ⊆
      (OmegaReg d γ)ᶜ ∪ (Qbad (n + K) ∪ Qbad (n + K + 1)) ∪ (Ebad (n + K) ∪ Ebad (n + K + 1)) ∪
        (⋃ z ∈ Z₁, (llclt1_exitSet hd hγ M Cex cex CregX CAX ε₀ m
          (n - ltpar_dn1 γ) (n - ltpar_dn1 γ) z)ᶜ) ∪
        ⋃ z ∈ Z₂, (llclt1_exitSet hd hγ M Cex cex CregX CAX ε₀ m
          (n - ltpar_dn2 γ K) (n - ltpar_dn2 γ K) z)ᶜ :=
    llclt1_compl_subset hd hγ M Cex cex CregX CAX ε₀ Creg CA splus m n y K hKdef.symm Z₁ Z₂
      (fun z hz ↦ (Set.Finite.mem_toFinset _).2 hz) (fun z hz ↦ (Set.Finite.mem_toFinset _).2 hz)
      _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) _ _ (fun _ ↦ rfl) (fun _ ↦ rfl)
  -- the sum
  have h2q : (0 : ℝ) ≤ 2 * q := by positivity
  have h2e : (0 : ℝ) ≤ 2 * e := by positivity
  have hQb : ∀ l, M.P.toMeasure (Qbad l) ≤ ENNReal.ofReal (2 * q) + ENNReal.ofReal (2 * q) :=
    fun l ↦ (measure_union_le _ _).trans (add_le_add (hQplus l) (hQminus l))
  have hEb : ∀ i, n + K ≤ i → M.P.toMeasure (Ebad i) ≤ ENNReal.ofReal (2 * e) :=
    fun i hi ↦ hcase _ _ (by omega) (by omega) y
  have hnat : ∀ k : ℕ, (k : ℝ≥0∞) = ENNReal.ofReal k := fun k ↦ (ENNReal.ofReal_natCast k).symm
  have hsum : M.P.toMeasure (llclt1_event hd hγ M Cex cex CregX CAX ε₀ Creg CA splus m n y)ᶜ ≤
      ENNReal.ofReal (8 * q + (2 + Z₁.card + Z₂.card) * (2 * e)) := by
    refine (measure_mono hcover).trans ?_
    refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans
      (add_le_add ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
        (add_le_add hreg.le ((measure_union_le _ _).trans (add_le_add (hQb _) (hQb _)))))
        ((measure_union_le _ _).trans (add_le_add (hEb _ le_rfl) (hEb _ (by omega))))))
      (hZ Z₁ _ (by omega)))) (hZ Z₂ _ (by omega))).trans (le_of_eq ?_))
    rw [hnat, hnat, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), zero_add]
    simp (disch := positivity) only [← ENNReal.ofReal_add]
    congr 1
    ring
  refine hsum.trans (ENNReal.ofReal_le_ofReal ?_)
  have hpow : (1 : ℝ) ≤ γ ^ (-(d / 12 : ℝ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hγ.1 hγ1.le
      (neg_nonpos.2 (by positivity))
  have hpts : (2 + Z₁.card + Z₂.card : ℝ) * (2 * e) ≤
      2 * (2 + 2 * 31 ^ d) * γ ^ (-(d / 12 : ℝ)) * e := by
    have h : (2 + Z₁.card + Z₂.card : ℝ) ≤ (2 + 2 * 31 ^ d) * γ ^ (-(d / 12 : ℝ)) := by
      linarith only [hcard₁, hcard₂, hpow]
    exact (mul_le_mul_of_nonneg_right h h2e).trans_eq (by ring)
  refine (add_le_add_right hpts _).trans ((hGc γ hγ.1 (hγ2.trans (min_le_right _ _))).trans
    (le_of_eq ?_))
  rw [zpow_neg, zpow_ofNat]
  ring_nf

end LagrangianIntermittency.Invariance
