module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cellOf
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.continuousSolution
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import LagrangianIntermittency.Frozen.Defs.pathIncrement
public import MatrixChaos.Frozen.Defs.IsEdgeFamily
public import MatrixChaos.Frozen.Defs.IsTreeData
public import MatrixChaos.Frozen.Defs.RootedMetricTree_branchHeight
public import MatrixChaos.Frozen.Defs.RootedMetricTree_edgeProduct
public import MatrixChaos.Frozen.Defs.RootedMetricTree_height
public import MatrixChaos.Frozen.Defs.brownianSL
public import LagrangianIntermittency.Frozen.Defs.gaussAbsMoment
public import LagrangianIntermittency.Frozen.Defs.lagExpect
import LagrangianIntermittency.Tree.Bind.Mixed
import LagrangianIntermittency.Tree.Gauss.Main

/-! # Proof of Theorem 3.21: increments at several times

`sections/01-statements.tex:424-446`, proof `sections/13-tree.tex:72-84`. The convergence in law is
`lltree_tendsto_law`, the moments are `lltree_tendsto_mixed`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity MarkovProcess
open LagrangianIntermittency.Tree
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency.Provider

noncomputable section

open scoped Classical in
/-- Theorem 3.21 (`01-statements.tex:424–446`), increments at several times. `r ≥ 2`, `0 < α₋ ≤ α₊`; for each
term scales `n < s_l < m − 2` and multipliers `α_l ∈ [α₋, α₊]` (`l = 1, …, r−1`, here `Fin (r−1)`) with
`s_l − n → ∞`, `m − s_l → ∞`, `H_m(s_l) → θ_l ∈ [0, λ]` (`e.L.lags`). `t_1 = 0`,
`t_{j+1} = t_j + τ_n + α_jτ_{s_j}`; `Δ_j = 3^{−n}(u(X_{(t_j+τ_n)∧T}) − u(X_{t_j∧T}))` (`e.L.increments`,
`T = T(□_m)`; `Δ°_j` with `T(□_{m−2})`); `𝔹_j` the cell matrix of the cell of `𝒞_n(□_{m−2})` containing
`X_{t_j}`, `0` if there is none. `λ_jj = λ`, `λ_ij = min_{i≤l<j} θ_l`; the tree data are valid (first clause).
For every tree `𝒯` with these heights and every edge family, with `F_j = F^𝒯(v_j)` and `Z_1, …, Z_r`
independent standard Gaussians independent of `(F_j)`: (a) `(𝔹_j, Δ_j)_j → (F_j, √2|F_jξ|Z_j)_j` in law; (b)
the same with `Δ°_j`, `e.L.mixed` for all real `p_j > 0`, `𝔼|Δ°_j|^{p_j} → 𝔤_{p_j}e^{A_d(p_j)λ}`, and for
`r = 2` `e.L.two` (`b = 1/(d+2)`). -/
theorem tendsto_increments_tree (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ) (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32)
    (hγ0 : Tendsto γ atTop (𝓝 0)) (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ)
    (hmn : Tendsto (fun N ↦ m N - n N) atTop atTop)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1)
    (r : ℕ) (hr : 2 ≤ r) (αm αp : ℝ) (hα : 0 < αm ∧ αm ≤ αp)
    (s : ℕ → Fin (r - 1) → ℤ) (hs : ∀ N l, n N < s N l ∧ s N l < m N - 2)
    (α : ℕ → Fin (r - 1) → ℝ) (hαN : ∀ N l, α N l ∈ Set.Icc αm αp)
    (hsn : ∀ l, Tendsto (fun N ↦ s N l - n N) atTop atTop)
    (hms : ∀ l, Tendsto (fun N ↦ m N - s N l) atTop atTop)
    (θ : Fin (r - 1) → ℝ) (hθ : ∀ l, θ l ∈ Set.Icc 0 lam)
    (hθlim : ∀ l, Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (s N l)) atTop (𝓝 (θ l))) :
    haveI : NeZero d := ⟨by omega⟩
    let lamT : Fin r → Fin r → ℝ := fun i j ↦
      if i = j then lam
      else ⨅ l : {l : Fin (r - 1) // min i.val j.val ≤ l.val ∧ l.val < max i.val j.val}, θ l
    let E : ℕ → ((ℤ → ShellField d) → ContinuousPath (Vec d) → ℝ≥0∞) → ℝ≥0∞ := fun N G ↦
      lagExpect (M N) hd (hγ N) (m N) G
    let τ : ℕ → ℝ := fun N ↦ diffusiveTime (M N) (n N)
    let u : ℕ → (ℤ → ShellField d) → Vec d → ℝ := fun N ↦ continuousSolution (M N) (m N) ξ
    let tj : ℕ → Fin r → ℝ := fun N j ↦
      (j : ℝ) * τ N + ∑ l : Fin (r - 1),
        if l.val < j.val then α N l * diffusiveTime (M N) (s N l) else 0
    let Bj : ℕ → (ℤ → ShellField d) → Vec d → Mat d := fun N ω x ↦
      if x ∈ cube (latticePt (n N) (cellOf (n N) x)) (n N) ∧
          cellOf (n N) x ∈ cellIndex d (n N) (m N - 2)
      then cubeMatrix (M N).nu_pos (m N) 0 (cube (latticePt (n N) (cellOf (n N) x)) (n N)) ω
      else 0
    let Δ : ℕ → ℤ → (ℤ → ShellField d) → ContinuousPath (Vec d) → Fin r → ℝ := fun N k ω w j ↦
      (3 : ℝ) ^ (-n N) * (pathIncrement (cube 0 k) (u N ω) (tj N j + τ N).toNNReal w -
        pathIncrement (cube 0 k) (u N ω) (tj N j).toNNReal w)
    let gp : ℝ → ℝ := fun p ↦ gaussAbsMoment p * Real.exp (growthExponent d p * lam)
    MatrixChaos.IsTreeData (fun _ ↦ lam) lamT ∧
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
      (T : MatrixChaos.RootedMetricTree r), T.height = (fun _ ↦ lam) → T.branchHeight = lamT →
    ∀ (Ω₁ : Type) [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
      (Ξ : Sym2 T.V → Ω₁ → Mat d),
      MatrixChaos.IsEdgeFamily T P₁ Ξ P₀ (MatrixChaos.brownianSL hG₀) →
      let Fj : Ω₁ → Fin r → Mat d := fun ω₁ j ↦ T.edgeProduct (fun e ↦ Ξ e ω₁) (T.mark j)
      let lim : ((Fin r → Mat d × ℝ) →ᵇ ℝ≥0) → ℝ≥0∞ := fun f ↦
        ∫⁻ ω₁, ∫⁻ z, f (fun j ↦ (Fj ω₁ j,
            Real.sqrt 2 * Book.Ch02.vecNorm (matVecMul (Fj ω₁ j) ξ) * z j))
          ∂(Measure.pi fun _ : Fin r ↦ gaussianReal 0 1) ∂P₁
      (∀ f : (Fin r → Mat d × ℝ) →ᵇ ℝ≥0,
        Tendsto (fun N ↦ E N fun ω w ↦
            f fun j ↦ (Bj N ω (w (tj N j).toNNReal), Δ N (m N) ω w j)) atTop (𝓝 (lim f))) ∧
      (∀ f : (Fin r → Mat d × ℝ) →ᵇ ℝ≥0,
        Tendsto (fun N ↦ E N fun ω w ↦
            f fun j ↦ (Bj N ω (w (tj N j).toNNReal), Δ N (m N - 2) ω w j)) atTop (𝓝 (lim f))) ∧
      (∀ p : Fin r → ℝ, (∀ j, 0 < p j) →
        Tendsto (fun N ↦ E N fun ω w ↦ ENNReal.ofReal (∏ j, |Δ N (m N - 2) ω w j| ^ p j)) atTop
          (𝓝 (ENNReal.ofReal ((∏ j, gp (p j)) *
            Real.exp (1 / ((d : ℝ) + 2) *
              ∑ i : Fin r, ∑ j : Fin r, if i < j then p i * p j * lamT i j else 0))))) ∧
      (∀ j : Fin r, ∀ p : ℝ, 0 < p →
        Tendsto (fun N ↦ E N fun ω w ↦ ENNReal.ofReal (|Δ N (m N - 2) ω w j| ^ p)) atTop
          (𝓝 (ENNReal.ofReal (gp p)))) ∧
      ∀ hr2 : r = 2, ∀ p q : ℝ, 0 < p → 0 < q →
        let j₁ : Fin r := ⟨0, by omega⟩
        let j₂ : Fin r := ⟨1, by omega⟩
        Tendsto (fun N ↦
            E N (fun ω w ↦ ENNReal.ofReal (|Δ N (m N - 2) ω w j₁| ^ p * |Δ N (m N - 2) ω w j₂| ^ q)) /
              (E N (fun ω w ↦ ENNReal.ofReal (|Δ N (m N - 2) ω w j₁| ^ p)) *
                E N (fun ω w ↦ ENNReal.ofReal (|Δ N (m N - 2) ω w j₂| ^ q)))) atTop
          (𝓝 (ENNReal.ofReal (Real.exp (p * q * θ ⟨0, by omega⟩ / ((d : ℝ) + 2))))) := by
  have : NeZero d := ⟨by omega⟩
  have _ := hθ -- `θ_l ∈ [0, λ]` is not needed: it follows from the heights
  intro lamT E τ u tj Bj Δ gp
  have hnm : ∀ N, n N ≤ m N - 2 := fun N ↦ by
    have := hs N ⟨0, by omega⟩
    omega
  refine ⟨(tendsto_tree_gauss d hd cstar hcstar R γ (fun N ↦ (hγ N).1) hγ0 M hM hRot m n hnm hϱ lam
    hlim ξ r (by omega) αm αp hα.1 s α hαN hsn hms θ hθlim).1,
    fun Ω₀ _ P₀ _ G₀ hG₀ T hT hTb Ω₁ _ P₁ _ Ξ hΞ ↦ ?_⟩
  intro Fj lim
  -- the frozen variables are `lltree_obs`
  have hobs : ∀ (k N : ℕ → ℤ) (i : ℕ) (ω : ℤ → ShellField d) (w : ContinuousPath (Vec d)),
      (fun j ↦ (Bj i ω (w (tj i j).toNNReal), Δ i (k i) ω w j)) =
        lltree_obs (M i) (m i) (n i) ξ (k i) (treeTime (M i) (n i) (s i) (α i)) ω w := by
    intro k _ i ω w
    classical
    funext j
    exact Prod.ext (lltree2_treeB_eq (M i) (m i) (n i) ω _).symm rfl
  -- convergence in law, for `Δ` (`k = m`) and `Δ°` (`k = m - 2`)
  have hlaw : ∀ k : ℕ → ℤ, (∀ N, m N - 2 ≤ k N) → ∀ f : (Fin r → Mat d × ℝ) →ᵇ ℝ≥0,
      Tendsto (fun N ↦ E N fun ω w ↦
        f fun j ↦ (Bj N ω (w (tj N j).toNNReal), Δ N (k N) ω w j)) atTop (𝓝 (lim f)) := by
    intro k hk f
    refine (lltree_tendsto_law d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hmn hϱ lam hlam hlim ξ
      hξ r hr αm αp hα s hs α hαN hsn hms θ hθlim hG₀ T hT hTb hΞ k hk f).congr fun N ↦ ?_
    exact congrArg (E N) (funext fun ω ↦ funext fun w ↦
      congrArg (fun y ↦ (f y : ℝ≥0∞)) (hobs k n N ω w).symm)
  have hmix := lltree_tendsto_mixed d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hmn hϱ lam hlam
    hlim ξ hξ r hr αm αp hα s hs α hαN hsn hms θ hθlim hG₀ T hT hTb hΞ
  -- the single moments are the mixed moments with all other exponents zero
  have hsingle : ∀ j : Fin r, ∀ p : ℝ, 0 < p →
      Tendsto (fun N ↦ E N fun ω w ↦ ENNReal.ofReal (|Δ N (m N - 2) ω w j| ^ p)) atTop
        (𝓝 (ENNReal.ofReal (gp p))) := by
    intro j p hp
    set q : Fin r → ℝ := Pi.single j p with hq
    have hq0 : ∀ i, 0 ≤ q i := fun i ↦ by
      by_cases h : i = j
      · subst h
        simp only [hq, Pi.single_eq_same, hp.le]
      · simp only [hq, Pi.single_eq_of_ne h, le_refl]
    have hg0 : gaussAbsMoment 0 * Real.exp (growthExponent d 0 * lam) = 1 := by
      have h1 : gaussAbsMoment 0 = 1 := by
        unfold gaussAbsMoment
        rw [Real.rpow_zero, one_mul, zero_add, Real.Gamma_one_half_eq,
          inv_mul_cancel₀ (Real.sqrt_pos.2 Real.pi_pos).ne']
      have h2 : growthExponent d 0 = 0 := by simp [growthExponent]
      rw [h1, h2, zero_mul, Real.exp_zero, mul_one]
    have hprod : (∏ i, gaussAbsMoment (q i) * Real.exp (growthExponent d (q i) * lam)) = gp p := by
      rw [Finset.prod_eq_single j (fun i _ h ↦ by rw [hq, Pi.single_eq_of_ne h, hg0])
        (fun h ↦ absurd (Finset.mem_univ j) h)]
      simp only [hq, Pi.single_eq_same, gp]
    have hcross : (∑ a, ∑ b, if a < b then q a * q b * treeLam lam θ a b else 0) = 0 := by
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      split_ifs with hab
      · by_cases ha : a = j
        · have hb : b ≠ j := fun h ↦ hab.ne (ha.trans h.symm)
          rw [hq, Pi.single_eq_of_ne hb, mul_zero, zero_mul]
        · rw [hq, Pi.single_eq_of_ne ha, zero_mul, zero_mul]
      · rfl
    have h := hmix q hq0
    rw [hprod, hcross, mul_zero, Real.exp_zero, mul_one] at h
    refine h.congr fun N ↦ congrArg (E N) (funext fun ω ↦ funext fun w ↦ ?_)
    congr 1
    rw [Finset.prod_eq_single j (fun i _ h ↦ by rw [hq, Pi.single_eq_of_ne h, Real.rpow_zero])
      (fun h ↦ absurd (Finset.mem_univ j) h), hq, Pi.single_eq_same]
    rfl
  refine ⟨hlaw m (fun N ↦ by omega), hlaw (fun N ↦ m N - 2) (fun _ ↦ le_rfl),
    fun p hp ↦ hmix p fun j ↦ (hp j).le, hsingle, fun hr2 p q hp hq ↦ ?_⟩
  -- `e.L.two`
  intro j₁ j₂
  have hpair : ∀ i : Fin r, i = j₁ ∨ i = j₂ := fun i ↦ by
    simp only [j₁, j₂, Fin.ext_iff]
    omega
  have h12 : j₁ ≠ j₂ := by
    simp [j₁, j₂, Fin.ext_iff]
  have huniv : (Finset.univ : Finset (Fin r)) = {j₁, j₂} := by
    ext i
    simpa using hpair i
  set v : Fin r → ℝ := fun i ↦ if i = j₁ then p else q with hv
  have hv1 : v j₁ = p := by simp [hv]
  have hv2 : v j₂ = q := by simp [hv, h12.symm]
  have hv0 : ∀ i, 0 ≤ v i := fun i ↦ by
    simp only [hv]
    split_ifs
    exacts [hp.le, hq.le]
  have hlt : j₁ < j₂ := by
    simp [j₁, j₂, Fin.lt_def]
  have hθ12 : treeLam lam θ j₁ j₂ = θ ⟨0, by omega⟩ := by
    have : Subsingleton (Fin (r - 1)) := Fin.subsingleton_iff_le_one.2 (by omega)
    have : Nonempty {l : Fin (r - 1) // min j₁.val j₂.val ≤ l.val ∧ l.val < max j₁.val j₂.val} :=
      ⟨⟨⟨0, by omega⟩, by simp [j₁, j₂]⟩⟩
    unfold treeLam
    rw [ite_eq_right h12]
    exact (iInf_congr fun l ↦ congrArg θ (Subsingleton.elim _ _)).trans ciInf_const
  have hcross : (∑ a, ∑ b, if a < b then v a * v b * treeLam lam θ a b else 0) =
      p * q * θ ⟨0, by omega⟩ := by
    simp only [huniv, Finset.sum_pair h12, lt_irrefl, hlt, hlt.not_gt, ite_true, ite_false,
      zero_add, add_zero, hv1, hv2, hθ12]
  have h := hmix v hv0
  rw [hcross, huniv, Finset.prod_pair h12, hv1, hv2] at h
  have hnum : Tendsto (fun N ↦ E N fun ω w ↦
      ENNReal.ofReal (|Δ N (m N - 2) ω w j₁| ^ p * |Δ N (m N - 2) ω w j₂| ^ q)) atTop
      (𝓝 (ENNReal.ofReal (gp p * gp q *
        Real.exp (1 / ((d : ℝ) + 2) * (p * q * θ ⟨0, by omega⟩))))) := by
    refine h.congr fun N ↦ congrArg (E N) (funext fun ω ↦ funext fun w ↦ ?_)
    congr 1
    rw [Finset.prod_pair h12, hv1, hv2]
    rfl
  have hgp : ∀ x : ℝ, 0 < x → 0 < gp x := fun x hx ↦ by
    refine mul_pos ?_ (Real.exp_pos _)
    unfold gaussAbsMoment
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _)
      (inv_pos.2 (Real.sqrt_pos.2 Real.pi_pos))) (Real.Gamma_pos_of_pos (by linarith))
  have hden := ENNReal.Tendsto.mul (hsingle j₁ p hp) (Or.inr ENNReal.ofReal_ne_top)
    (hsingle j₂ q hq) (Or.inr ENNReal.ofReal_ne_top)
  have hden0 : ENNReal.ofReal (gp p) * ENNReal.ofReal (gp q) ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.2 (hgp p hp)).ne' (ENNReal.ofReal_pos.2 (hgp q hq)).ne'
  have hdiv := ENNReal.Tendsto.div hnum (Or.inr hden0) hden (Or.inr ENNReal.ofReal_ne_top)
  have e : ENNReal.ofReal (gp p * gp q *
        Real.exp (1 / ((d : ℝ) + 2) * (p * q * θ ⟨0, by omega⟩))) /
      (ENNReal.ofReal (gp p) * ENNReal.ofReal (gp q)) =
      ENNReal.ofReal (Real.exp (p * q * θ ⟨0, by omega⟩ / ((d : ℝ) + 2))) := by
    rw [← ENNReal.ofReal_mul (hgp p hp).le,
      ← ENNReal.ofReal_div_of_pos (mul_pos (hgp p hp) (hgp q hq)),
      mul_div_cancel_left₀ _ (mul_pos (hgp p hp) (hgp q hq)).ne', one_div_mul_eq_div]
  rw [e] at hdiv
  exact hdiv

end

end LagrangianIntermittency.Provider
