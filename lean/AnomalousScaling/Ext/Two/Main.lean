module

public import AnomalousScaling.Interfaces.TwoLevel
public import AnomalousScaling.Ext.Two.Profile
import AnomalousScaling.Ext.Roots.Profile
import AnomalousScaling.Ext.Two.Product
import AnomalousScaling.Discharge.SecondOrderB
import AnomalousScaling.Discharge.TwoLevel
import AnomalousScaling.TwoLevel.A2.Main

/-!
# Theorem 9.2 for orders from one

AZ `sections/09-two-levels.tex:59-80` (Theorem 9.2 (a), (b), (c)) in the range `𝓡_1(c, γ₀)` of *The
multifractal structure* (`06-pressure.tex:7`), `1 ≤ p ≤ c (γh)^{-1/2}`, with the independent condition
`q'γh⁴ ≤ 1` of (b), and with all three parts for the same constants `C, c₀, γ₀, E₀, C_𝔱₀` (*The multifractal
structure* uses (a) and (c) at one configuration, `06-pressure.tex:31`).

**Argument.** Every estimate of Theorem 9.2 at the order `p ∈ [1, 2)` follows from the one at the
order `p' = max p 2`, for the same expansions. The deterministic parts (the `L²` sizes, the
decay `3^{-(7/8-γ)(L-l)}`, the equations of `w` and `w'`, the slope `Σ`, its linear part and its
centering) do not depend on `p`. The expansions are admissible with the same degree `D`, and their
norm `𝔫_q` depends on `p` only through the base profile `𝔱_{𝔯_*}(p)`, which is at most four times
`𝔱_{𝔯_*}(p')` (`exists_orderOne_threshold`, `07:62-67`); so `𝔫_q^{(p)} ≤ 4^D 𝔫_q^{(p')}`
(`IsAdmissibleAtRoot.of_profile_le`), and `𝔫_q` is nondecreasing in `q`, so the bounds at the orders
`[q_* p, M_* p]` are read off at the top order `M_* p'` of the theorem at `p'`. Here `p' ≤ 2p`, and
`p'` is in the range of `two_level_a`, `two_level_b` and `two_level_c` once `γ₀` is small
(`2 ≤ c (γh)^{-1/2}`). The only clause that is not monotone in the order is the product bound of
(c), whose right side contains `‖X‖_{L^{2q_* p}}`: it is derived from the bound at `2 q_* p` by Hölder
(`IsAdmissibleAtRoot.mul_outside`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open AnomalousScaling.Root AnomalousScaling.TwoLevel
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.TwoLevel

/-- `4^D · ofReal x ≤ ofReal y` from the real inequality. -/
private theorem four_pow_mul_ofReal_le {D : ℕ} {x y : ℝ} (hxy : 4 ^ D * x ≤ y) :
    (4 : ℝ≥0∞) ^ D * ENNReal.ofReal x ≤ ENNReal.ofReal y := by
  rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_pow (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hxy

/-- The orders `[q_* p, M_* p]` of a bound transfer to `[q_* p', M_* p']`, `p ≤ p'`: every order `q`
of the first range lies below the top order `M_* p'` of the second. -/
private theorem exists_order_ge_of_orders {D : ℕ} {qs Ms p p' : ℝ} (hqs : 0 ≤ qs) (hqM : qs ≤ Ms)
    (hp : 0 ≤ p) (hpp : p ≤ p') {b' b : ℝ≥0∞ → ℝ≥0∞}
    (hb : ∀ q : ℝ≥0∞, ENNReal.ofReal (qs * p) ≤ q → q ≤ ENNReal.ofReal (Ms * p) →
      4 ^ D * b' (ENNReal.ofReal (Ms * p')) ≤ b q) (q : ℝ≥0∞) :
    ∃ q' ≥ q, 4 ^ D * (if ENNReal.ofReal (qs * p') ≤ q' ∧ q' ≤ ENNReal.ofReal (Ms * p')
        then b' q' else ⊤) ≤
      if ENNReal.ofReal (qs * p) ≤ q ∧ q ≤ ENNReal.ofReal (Ms * p) then b q else ⊤ := by
  by_cases hq : ENNReal.ofReal (qs * p) ≤ q ∧ q ≤ ENNReal.ofReal (Ms * p)
  · have hMs : 0 ≤ Ms := hqs.trans hqM
    refine ⟨ENNReal.ofReal (Ms * p'), hq.2.trans (ENNReal.ofReal_le_ofReal
      (by nlinarith only [hMs, hpp])), ?_⟩
    rw [ite_eq_left ⟨ENNReal.ofReal_le_ofReal (by nlinarith only [hp, hpp, hqM, hqs]), le_rfl⟩, ite_eq_left hq]
    exact hb q hq.1 hq.2
  · exact ⟨q, le_rfl, by rw [ite_eq_right hq]; exact le_top⟩

/-- The two orders `q_* p ≤ 2 q_* p` of a bound transfer to `q_* p'`, `2 q_* p'` for `p ≤ p'`. -/
private theorem exists_order_ge_of_pair {D : ℕ} {qs p p' : ℝ} (hqs : 0 < qs) (hp : 0 < p) (hpp : p ≤ p')
    (b₁ b₂ : ℝ≥0∞) (q : ℝ≥0∞) :
    ∃ q' ≥ q, 4 ^ D * (if q' = ENNReal.ofReal (qs * p') then b₁
        else if q' = ENNReal.ofReal (2 * qs * p') then b₂ else ⊤) ≤
      if q = ENNReal.ofReal (qs * p) then 4 ^ D * b₁
        else if q = ENNReal.ofReal (2 * qs * p) then 4 ^ D * b₂ else ⊤ := by
  have hqp : 0 < qs * p' := mul_pos hqs (hp.trans_le hpp)
  by_cases h1 : q = ENNReal.ofReal (qs * p)
  · refine ⟨ENNReal.ofReal (qs * p'), h1 ▸ ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hpp hqs.le), ?_⟩
    rw [ite_eq_left rfl, ite_eq_left h1]
  by_cases h2 : q = ENNReal.ofReal (2 * qs * p)
  · refine ⟨ENNReal.ofReal (2 * qs * p'), h2 ▸ ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hpp (by linarith only [hqs])), ?_⟩
    have hne : ENNReal.ofReal (2 * qs * p') ≠ ENNReal.ofReal (qs * p') := fun h ↦ by
      have := (ENNReal.ofReal_eq_ofReal_iff (by linarith only [hqp, hqs, hp, hpp]) hqp.le).1 h
      nlinarith only [this, hqp]
    rw [ite_eq_right hne, ite_eq_left rfl, ite_eq_right h1, ite_eq_left h2]
  · exact ⟨q, le_rfl, by rw [ite_eq_right h1, ite_eq_right h2]; exact le_top⟩

/-- The scalar loss of a bound at the order `p'`, read at `p`, `p' ≤ 2 p`. -/
private theorem four_pow_mul_le_of_le {D : ℕ} {C Cm K x x' : ℝ} (hC : 0 ≤ C) (hCm : C ≤ Cm)
    (hK : 2 * 4 ^ D ≤ K) (hx : 0 ≤ x) (hx' : x' ≤ 2 * x) : 4 ^ D * (C * x') ≤ K * Cm * x := by
  have h4 : (0 : ℝ) ≤ 4 ^ D := by positivity
  have hm : 0 ≤ Cm := hC.trans hCm
  calc 4 ^ D * (C * x') ≤ 4 ^ D * (C * (2 * x)) := by gcongr
    _ = (2 * 4 ^ D) * C * x := by ring
    _ ≤ K * Cm * x := by
      have hK0 : 0 ≤ K := by linarith only [hK, h4]
      gcongr

/-- A constant bound at the order `p'` is a constant bound at `p`. -/
private theorem four_pow_mul_le_of_const {D : ℕ} {C Cm K : ℝ} (hC : 0 ≤ C) (hCm : C ≤ Cm)
    (hK : 2 * 4 ^ D ≤ K) : 4 ^ D * C ≤ K * Cm := by
  simpa using four_pow_mul_le_of_le (x := 1) (x' := 1) hC hCm hK zero_le_one (by norm_num)

/-- The root of the top order `M_* p'` is at most `A` times the root of any order `q` above
`q_* p`, when `M_* p' ≤ A q`. -/
private theorem sqrt_le_mul_sqrt_of_le {A x q γ : ℝ} (hA : 1 ≤ A) (hx : x ≤ A * q) (hγ : 0 ≤ γ) :
    Real.sqrt (x * γ) ≤ A * Real.sqrt (q * γ) := by
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  calc Real.sqrt (x * γ) ≤ Real.sqrt (A * (q * γ)) :=
        Real.sqrt_le_sqrt (by nlinarith only [mul_le_mul_of_nonneg_right hx hγ])
    _ = Real.sqrt A * Real.sqrt (q * γ) := Real.sqrt_mul hA0 _
    _ ≤ A * Real.sqrt (q * γ) := by
        gcongr
        rw [Real.sqrt_le_left hA0]
        nlinarith only [hA]

/-- **Theorem 9.2** (`t.two.level`, `09:59-80`) in the range `𝓡_1(c, γ₀)`: parts (a), (b) and (c) for the
same constants, at every configuration, for orders `1 ≤ p ≤ c (γh)^{-1/2}`. The binders are those
of `TwoLevelAStmt`, `TwoLevelBStmt` and `TwoLevelCStmt`, with `Cδ` and `C_hom` both quantified in
front (`C_hom₀` depends only on the data). -/
theorem two_level_of_one_le :
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ cstar κ : ℝ, cstar ∈ Set.Ioc 0 (3 / 2) →
    κ ∈ Set.Ioo (2 / 3) 1 →
  ∃ Chom₀ : ℝ, 8 ≤ Chom₀ ∧ ∀ Chom : ℝ, Chom₀ ≤ Chom →
  ∀ Cδ : ℝ, 1 ≤ Cδ → ∀ cT ∈ Set.Ioc (0 : ℝ) 1,
  ∀ ε₀ δcnt CX : ℝ, ε₀ ∈ Set.Ioc 0 (1 / 4) → δcnt ∈ Set.Ioc 0 1 → 1 ≤ CX →
    AnomalousScaling.Prelim.IsRegularityTriple d cstar ε₀ δcnt CX →
  ∀ (J0 Nstar aStar : ℕ) (sf s₀ : ℝ), 32 ≤ aStar → 0 < sf → sf ≤ (128 * (Nstar : ℝ))⁻¹ → 0 < s₀ →
    s₀ < min (1 / 32) (sf / 8) →
  ∃ E₀ : ℝ, ∀ (Estar : ℝ) (N D : ℕ), E₀ ≤ Estar →
    Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
    max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
    2 ^ 12 * N ≤ D →
  ∃ Ct₀ : ℝ, 1 ≤ Ct₀ ∧ ∀ Ct : ℝ, Ct₀ ≤ Ct →
  ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
  ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
  ∀ γ p : ℝ, 0 < γ → γ ≤ γ₀ → 1 ≤ p →
    p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
  ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    let h := (blockLength κ M.gamma).toNat
    let rs := rStar cT cstar M.gamma h
    let qs : ℝ := 16 * ((D : ℝ) + 3)
    let Ms : ℝ := 2 ^ 14 * N * qs
    let inOrders := fun q : ℝ≥0∞ ↦ ENNReal.ofReal (qs * p) ≤ q ∧ q ≤ ENNReal.ofReal (Ms * p)
    let B := fun (b : ℝ≥0∞) (q : ℝ≥0∞) ↦ if inOrders q then b else ⊤
    let cH := (2 * Chom * Real.log 3)⁻¹
  ∀ (n : ℤ) (h3 : ℕ) (L' L m : ℤ) (hs : IsTwoScales n h J0 Nstar h3 L' L m)
    (i : pairIndex d n L' L m),
    let Wz := cube (latticePt n i.1.1) L
    let W' := cube (latticePt n i.1.2) L'
    let Um := cube (latticePt n (0 : Fin d → ℤ)) m
    let avgL2 := fun (U : Set (Vec d)) (G : Vec d → Vec d) ↦
      ((volume U)⁻¹ * ∫⁻ x in U, ENNReal.ofReal (vecNorm (G x) ^ 2)) ^ (1 / 2 : ℝ)
    let decay := fun (top l : ℤ) ↦ ENNReal.ofReal ((3 : ℝ) ^ (-((7 / 8 - γ) * ((top - l : ℤ) : ℝ))))
    -- Theorem 9.2(c)
    ((∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d,
      MemVectorL2 Wz (twoG M n L m i.1.1 ω ξ) ∧ MemVectorL2 W' (twoG' M hs.order i ω ξ) ∧
      (∃ F : H1Function Wz, F.toFun =ᵐ[volume.restrict Wz] twoW M hs.order i ω ξ ∧
        IsDivFormWeakSolutionOn (coeffField M.nu L ω) Wz F (twoG M n L m i.1.1 ω ξ)) ∧
      ∃ F : H1Function W', F.toFun =ᵐ[volume.restrict W'] twoW' M hs.order i ω ξ ∧
        IsDivFormWeakSolutionOn (coeffField M.nu L' ω) W' F (twoG' M hs.order i ω ξ)) ∧
    ∃ Y' : (ℤ → ShellField d) → ℝ≥0∞,
      (∀ (Wr : Window d) (T : Finset ℤ), (Wr.rot : Mat d) = 1 → Wr.centre = latticePt n i.1.2 →
        Wr.scale = L' → IsRoot h Nstar Wr L T →
        (∃ b₁ b₂ : ℝ≥0∞, b₁ + b₂ ≤ ENNReal.ofReal (C * p * γ) ∧
          IsAdmissibleAtRoot M CX δcnt ε₀ h T Wr L s₀ rs Ct p D aStar Y'
            fun q ↦ if q = ENNReal.ofReal (qs * p) then b₁
              else if q = ENNReal.ofReal (2 * qs * p) then b₂ else ⊤) ∧
        ∀ X : (ℤ → ShellField d) → ℝ≥0∞, Measurable[sigmaGT M L'] X →
          IsAdmissibleAtRoot M CX δcnt ε₀ h T Wr L s₀ rs Ct p D aStar (fun ω ↦ X ω * Y' ω)
            fun q ↦ if q = ENNReal.ofReal (qs * p) then
                ENNReal.ofReal (C * p * γ) *
                  eLpNorm X (ENNReal.ofReal (2 * qs * p)) (completedLaw M)
              else ⊤) ∧
      ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d,
        normalizedSize (sigmaBar M) Cδ L' W' (twoW' M hs.order i ω ξ) (twoG' M hs.order i ω ξ) ≤
          Y' ω * ENNReal.ofReal (vecNorm ξ)) ∧
  ∀ (v : Fin d → ℤ) (hv : v - i.1.2 ∈ subcubeIndex d n (L' - h3 - 2) (L' - 2)),
    let cr := L' - h3
    let Slin := fun ω ↦ twoLinearSlope M hs.order cr i ω
    -- Theorem 9.2(a)
    ((∃ Y₁ 𝔇 Y₀ Yosc : (ℤ → ShellField d) → ℝ≥0∞,
      IsAdmissibleForConfig M CX δcnt ε₀ s₀ rs Ct p D 16 hs i v hv Y₁
        (B (ENNReal.ofReal (C * Real.sqrt (p * γ)))) ∧
      IsAdmissibleForConfig M CX δcnt ε₀ s₀ rs Ct p D 16 hs i v hv 𝔇
        (B (ENNReal.ofReal (C * Real.sqrt (p * γ)))) ∧
      IsAdmissibleAtV M CX δcnt ε₀ s₀ rs Ct p D aStar hs i v hv Y₀ (B (ENNReal.ofReal C)) ∧
      IsAdmissibleAtV M CX δcnt ε₀ s₀ rs Ct p D aStar hs i v hv Yosc
        (B (ENNReal.ofReal (C * Real.sqrt (p * γ)))) ∧
      ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d,
        let gradU := solutionGrad Um (cube_isDomain _ m) (coeffField M.nu m ω)
          (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain _ m).2.1) ξ 0
        normalizedSize (sigmaBar M) Cδ L Wz (twoW M hs.order i ω ξ) (twoG M n L m i.1.1 ω ξ) ≤
            Y₁ ω * ENNReal.ofReal (vecNorm ξ) ∧
          (∀ (x : Vec d) (l : ℤ), l ≤ L → cube x l ⊆ Wz →
            sizeDelta (sigmaBar M) l (cube x l) (twoG M n L m i.1.1 ω ξ) ≤
              𝔇 ω * ENNReal.ofReal (vecNorm ξ) * decay L l) ∧
          (∀ l : ℤ, cr < l → l < m →
            ENNReal.ofReal (cubeOscillation (cube (latticePt n i.1.2) l) l
                fun x ↦ twoU M n m ω ξ x - vecDot ξ x) ≤
              (h : ℝ≥0∞) * Yosc ω * ENNReal.ofReal (vecNorm ξ)) ∧
          ENNReal.ofReal ((sigmaBar M cr) ^ (-(1 / 2 : ℝ)) * Real.sqrt M.nu) * avgL2 Um gradU ≤
            Y₀ ω * ENNReal.ofReal (vecNorm ξ) ∧
          ∀ l : ℤ, cr < l → l < m →
            ENNReal.ofReal ((sigmaBar M cr) ^ (-(1 / 2 : ℝ)) * Real.sqrt M.nu) *
                avgL2 (cube (latticePt n i.1.2) l) gradU ≤
              Y₀ ω * ENNReal.ofReal (vecNorm ξ)) ∧
    ∃ 𝔇' : (ℤ → ShellField d) → ℝ≥0∞,
      (∀ (Wr : Window d) (T : Finset ℤ), (Wr.rot : Mat d) = 1 → Wr.centre = latticePt n i.1.2 →
        Wr.scale = L' → IsRoot h Nstar Wr L T →
        IsAdmissibleAtRoot M CX δcnt ε₀ h T Wr L s₀ rs Ct p D 16 𝔇'
          fun q ↦ if inOrders q then ENNReal.ofReal (C * Real.sqrt (q.toReal * γ)) else ⊤) ∧
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (f : H1Function Wz) (g₀ : Vec d → Vec d) (𝔡 : ℝ≥0∞),
        MemVectorL2 Wz g₀ → IsDivFormWeakSolutionOn (coeffField M.nu L ω) Wz f g₀ →
        (∀ (x : Vec d) (l : ℤ), l ≤ L → cube x l ⊆ Wz →
          sizeDelta (sigmaBar M) l (cube x l) g₀ ≤ 𝔡 * decay L l) →
        ∀ (x : Vec d) (l : ℤ), l ≤ L' → cube x l ⊆ W' →
          sizeDelta (sigmaBar M) l (cube x l)
              (fun y ↦ (f y - volumeAverage W' f) • bandForcing ω L L' y) ≤
            𝔇' ω * (ENNReal.ofReal (cubeOscillation (cube (latticePt n i.1.2) (L' + 1)) (L' + 1)
              f) + 𝔡) * decay L' l) ∧
    -- Theorem 9.2(b)
    ((∃ (Θ : ℤ → ShellField d → Mat d) (Bm : ℤ → ℤ → ShellField d → ShellField d → Mat d),
      (∀ k, Integrable (fun ω : ℤ → ShellField d ↦ Θ k (ω k)) M.P.toMeasure ∧
        ∫ ω, Θ k (ω k) ∂M.P.toMeasure = 0) ∧
      (∀ k k', Integrable (fun ω : ℤ → ShellField d ↦ Bm k k' (ω k) (ω k')) M.P.toMeasure ∧
        AnomalousScaling.SubGaussian.CondCentred (mΩ := MeasurableSpace.pi)
          (fun ω : ℤ → ShellField d ↦ Bm k k' (ω k) (ω k'))
          (MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k') inferInstance)
          M.P.toMeasure) ∧
      ∀ᵐ ω ∂M.P.toMeasure, Slin ω =
        (∑ k ∈ Finset.Ioc cr m, Θ k (ω k)) +
          ∑ k ∈ Finset.Ioc cr L, ∑ k' ∈ Finset.Ioc L m, Bm k k' (ω k) (ω k')) ∧
    (∀ q' : ℝ, 1 ≤ q' → q' * γ * (h : ℝ) ^ 4 ≤ 1 →
      eLpNorm (fun ω ↦ matrixOperatorNorm (Slin ω)) (ENNReal.ofReal q') M.P.toMeasure ≤
        ENNReal.ofReal (C * Real.sqrt (q' * γ))) ∧
    ∃ (K : ℕ) (G Y : Fin K → (ℤ → ShellField d) → ℝ≥0∞) (bnd : Fin K → ℝ≥0∞)
      (Y₂ : (ℤ → ShellField d) → ℝ≥0∞),
      (K : ℝ) ≤ C * (1 + ((m - cr : ℤ) : ℝ)) ^ 2 ∧
      (∀ a, Measurable[sigmaIoc M cr m] (G a) ∧
        ∀ q' : ℝ, 1 ≤ q' →
          eLpNorm (G a) (ENNReal.ofReal q') (completedLaw M) ≤
            ENNReal.ofReal (C * Real.sqrt (q' * γ))) ∧
      (∀ a, IsAdmissibleAtV M CX δcnt ε₀ s₀ rs Ct p D aStar hs i v hv (Y a) (B (bnd a))) ∧
      ∑ a, bnd a ≤ ENNReal.ofReal (C * Real.sqrt (p * γ) * (h : ℝ) ^ C * γ ^ (-(1 / 64 : ℝ))) ∧
      IsAdmissibleAtV M CX δcnt ε₀ s₀ rs Ct p D aStar hs i v hv Y₂
        (B (ENNReal.ofReal (C * Real.sqrt (p * γ) *
            ((1 + ((L - cr : ℤ) : ℝ)) * (3 : ℝ) ^ (-(cH * ((L - cr : ℤ) : ℝ))) +
              h * Real.sqrt γ) + C * p * γ))) ∧
      ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d,
        ENNReal.ofReal (vecNorm (matVecMul (coarseSlope M hs.order i ω - Slin ω) ξ)) ≤
          ENNReal.ofReal (vecNorm ξ) * ((∑ a, G a ω * Y a ω) + Y₂ ω)) := by
  intro d _ hd cstar κ hcstar hκ
  obtain ⟨Chom₀, hChom₀, HB⟩ := two_level_b d hd cstar κ hcstar hκ
  refine ⟨Chom₀, hChom₀, fun Chom hChom Cδ hCδ cT hcT ε₀ δcnt CX hε₀ hδcnt hCX htriple J0 Nstar
    aStar sf s₀ haStar hsf hsfN hs₀ hs₀f ↦ ?_⟩
  obtain ⟨EB, HB⟩ := HB Chom hChom cT hcT ε₀ δcnt CX hε₀ hδcnt hCX htriple J0 Nstar aStar sf s₀
    haStar hsf hsfN hs₀ hs₀f
  obtain ⟨EA, HA⟩ := two_level_a d hd cstar κ hcstar hκ Cδ hCδ cT hcT ε₀ δcnt CX hε₀ hδcnt hCX
    htriple J0 Nstar aStar sf s₀ haStar hsf hsfN hs₀ hs₀f
  obtain ⟨EC, HC⟩ := two_level_c d hd cstar κ hcstar hκ Cδ hCδ cT hcT ε₀ δcnt CX hε₀ hδcnt hCX
    htriple J0 Nstar aStar sf s₀ haStar hsf hsfN hs₀ hs₀f
  refine ⟨max (max (max EA EB) EC) 0, fun Estar N D hE h1 h2 h3 ↦ ?_⟩
  have hE0 : 0 ≤ Estar := (le_max_right _ _).trans hE
  have hEA : EA ≤ Estar := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hE
  have hEB : EB ≤ Estar := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hE
  have hEC : EC ≤ Estar := ((le_max_right _ _).trans (le_max_left _ _)).trans hE
  have hN : 1 ≤ N := by
    have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have : (0 : ℝ) < N := by
      by_contra hneg
      have : (N : ℝ) = 0 := by
        have := Nat.cast_nonneg (α := ℝ) N
        linarith only [this, not_lt.1 hneg]
      rw [this] at h1
      have := le_max_left (1 : ℝ) (20 * Real.log 3 / κ)
      linarith only [h1, hE0, this]
    exact_mod_cast this
  obtain ⟨CtA, hCtA, HA⟩ := HA Estar N D hEA h1 h2 h3
  obtain ⟨CtB, hCtB, HB⟩ := HB Estar N D hEB h1 h2 h3
  obtain ⟨CtC, hCtC, HC⟩ := HC Estar N D hEC h1 h2 h3
  refine ⟨max (max CtA CtB) CtC, hCtA.trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun Ct hCt ↦ ?_⟩
  obtain ⟨Ca, c₀a, hCa, hc₀a, HA⟩ := HA Ct ((le_max_left _ _).trans ((le_max_left _ _).trans hCt))
  obtain ⟨Cb, c₀b, hCb, hc₀b, HB⟩ := HB Ct ((le_max_right _ _).trans ((le_max_left _ _).trans hCt))
  obtain ⟨Cc, c₀c, hCc, hc₀c, HC⟩ := HC Ct ((le_max_right _ _).trans hCt)
  set Cm : ℝ := max (max Ca Cb) Cc with hCm
  set K : ℝ := 2 ^ 15 * N * 4 ^ D with hK
  have hCm1 : 1 ≤ Cm := hCa.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hK2 : 2 * 4 ^ D ≤ K := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h4 : (0 : ℝ) ≤ 4 ^ D := by positivity
    rw [hK]; nlinarith only [this, h4]
  refine ⟨K * Cm, min (min c₀a c₀b) c₀c, ?_, ⟨lt_min (lt_min hc₀a.1 hc₀b.1) hc₀c.1,
    (min_le_right _ _).trans hc₀c.2⟩, fun c hc ↦ ?_⟩
  · exact one_le_mul_of_one_le_of_one_le (by nlinarith only [hK2, one_le_pow₀ (show (1 : ℝ) ≤ 4 by norm_num) (n := D)]) hCm1
  obtain ⟨γa, hγa, HA⟩ := HA c ⟨hc.1, hc.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  obtain ⟨γb, hγb, HB⟩ := HB c ⟨hc.1, hc.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  obtain ⟨γc, hγc, HC⟩ := HC c ⟨hc.1, hc.2.trans (min_le_right _ _)⟩
  obtain ⟨γ₁, hγ₁, hthr⟩ := exists_orderOne_threshold hκ.1 hcstar.1 hc.1
  refine ⟨min (min (min γa γb) γc) γ₁, ⟨lt_min (lt_min (lt_min hγa.1 hγb.1) hγc.1) hγ₁,
    ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))).trans hγa.2⟩, ?_⟩
  intro γ p hγ hγγ hp hpc M hM hrot
  have hγa' : γ ≤ γa := hγγ.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hγb' : γ ≤ γb := hγγ.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hγc' : γ ≤ γc := hγγ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγ₁' : γ ≤ γ₁ := hγγ.trans (min_le_right _ _)
  have hCt1 : 1 ≤ Ct := hCtA.trans ((le_max_left _ _).trans ((le_max_left _ _).trans hCt))
  obtain ⟨h2, hprof⟩ := hthr γ p hγ hγ₁' hp
  have hMγ : M.gamma = γ := hM.1
  have hγ256 : γ ≤ 1 / 256 := hγa'.trans hγa.2
  have hnon : 0 ≤ blockLength κ γ :=
    Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _))
  have hh : (((blockLength κ γ).toNat : ℕ) : ℤ) = blockLength κ γ := Int.toNat_of_nonneg hnon
  have h4 : 4 ≤ (blockLength κ γ).toNat := Range.four_le_block_length hγ hγ256 hκ.1 hh
  have hP : radiusProfile Ct p M.gamma (rStar cT cstar M.gamma (blockLength κ M.gamma).toNat) 0 ≤
      4 * radiusProfile Ct (max p 2) M.gamma
        (rStar cT cstar M.gamma (blockLength κ M.gamma).toNat) 0 := by
    rw [hMγ]
    exact hprof _ hh cT hcT.1.le hcT.2 Ct hCt1
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hp2 : max p 2 ≤ 2 * p := max_le (by linarith only [hp]) (by linarith only [hp])
  have hpp : p ≤ max p 2 := le_max_left _ _
  have hs2 : Real.sqrt (max p 2 * γ) ≤ 2 * Real.sqrt (p * γ) := by
    refine (Real.sqrt_le_sqrt (show max p 2 * γ ≤ 4 * (p * γ) by
      nlinarith only [mul_le_mul_of_nonneg_right hp2 hγ.le, hp, hγ])).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrng : ∀ γx : ℝ, γ ≤ γx → (γ, max p 2) ∈ admissibleRange κ c γx := fun γx hγx ↦
    ⟨hγ, hγx, le_max_right _ _, max_le hpc h2⟩
  intro h rs qs Ms inOrders B cH n h3 L' L m hs i Wz W' Um avgL2 decay
  refine ⟨?_, fun v hv ↦ ?_⟩
  · obtain ⟨hsol, Y', hY', hae⟩ := HC γ (max p 2) (hrng γc hγc') M hM hrot n h3 L' L m hs i
    refine ⟨hsol, Y', fun Wr T hR hcen hsc hroot ↦ ?_, hae⟩
    obtain ⟨⟨b₁, b₂, hb, hadm⟩, -⟩ := hY' Wr T hR hcen hsc hroot
    have hqs : 0 < qs := by positivity
    have hadm' : IsAdmissibleAtRoot M CX δcnt ε₀ h T Wr L s₀ rs Ct p D aStar Y'
        fun q ↦ if q = ENNReal.ofReal (qs * p) then 4 ^ D * b₁
          else if q = ENNReal.ofReal (2 * qs * p) then 4 ^ D * b₂ else ⊤ :=
      hadm.of_profile_le hP (exists_order_ge_of_pair hqs (zero_lt_one.trans_le hp) hpp b₁ b₂)
    have hsum : 4 ^ D * b₁ + 4 ^ D * b₂ ≤ ENNReal.ofReal (K * Cm * p * γ) := by
      rw [← mul_add]
      refine (mul_le_mul' le_rfl hb).trans (four_pow_mul_ofReal_le ?_)
      have := four_pow_mul_le_of_le (D := D) (le_trans (zero_le_one.trans hCc) le_rfl)
        (le_max_right (max Ca Cb) Cc) hK2 (mul_nonneg hp0 hγ.le)
        (show max p 2 * γ ≤ 2 * (p * γ) by nlinarith only [hp2, hγ])
      linarith only [this]
    refine ⟨⟨4 ^ D * b₁, 4 ^ D * b₂, hsum, hadm'⟩, fun X hX ↦ ?_⟩
    have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (qs * p) := by
      rw [ENNReal.one_le_ofReal]
      nlinarith only [hqs, hp, show (48 : ℝ) ≤ qs by
        have : (0 : ℝ) ≤ D := Nat.cast_nonneg D
        simp only [qs]; linarith only [this]]
    have e2 : 2 * ENNReal.ofReal (qs * p) = ENNReal.ofReal (2 * qs * p) := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
    have hne : ENNReal.ofReal (2 * qs * p) ≠ ENNReal.ofReal (qs * p) := fun h ↦ by
      have := (ENNReal.ofReal_eq_ofReal_iff (by nlinarith only [hqs, hp]) (by nlinarith only [hqs, hp])).1 h
      nlinarith only [this, hqs, hp]
    have := hadm'.mul_outside (X := X) (by rw [hsc]; exact hX) hq1 ENNReal.ofReal_ne_top
      (b := ENNReal.ofReal (K * Cm * p * γ)) (by
        rw [e2, ite_eq_right hne, ite_eq_left rfl]
        exact le_add_self.trans hsum)
    rwa [e2] at this
  · intro cr Slin
    refine ⟨?_, ?_⟩
    · obtain ⟨⟨Y₁, 𝔇, Y₀, Yosc, h₁, h₂, h₃, h₄, hae⟩, 𝔇', h₅, hae'⟩ :=
        HA γ (max p 2) (hrng γa hγa') M hM hrot n h3 L' L m hs i v hv
      have hCaCm : Ca ≤ Cm := (le_max_left _ _).trans (le_max_left _ _)
      have hCa0 : 0 ≤ Ca := zero_le_one.trans hCa
      have hqs0 : 0 ≤ qs := by positivity
      have hqM : qs ≤ Ms := by
        have : (1 : ℝ) ≤ N := by exact_mod_cast hN
        show qs ≤ 2 ^ 14 * N * qs
        nlinarith only [this, hqs0, show (1 : ℝ) ≤ 2 ^ 14 by norm_num]
      have hbs : 4 ^ D * ENNReal.ofReal (Ca * Real.sqrt (max p 2 * γ)) ≤
          ENNReal.ofReal (K * Cm * Real.sqrt (p * γ)) :=
        four_pow_mul_ofReal_le (four_pow_mul_le_of_le (by positivity) hCaCm hK2
          (Real.sqrt_nonneg _) hs2)
      have hb1 : 4 ^ D * ENNReal.ofReal Ca ≤ ENNReal.ofReal (K * Cm) :=
        four_pow_mul_ofReal_le (four_pow_mul_le_of_const hCa0 hCaCm hK2)
      refine ⟨⟨Y₁, 𝔇, Y₀, Yosc,
        h₁.of_profile_le hP (exists_order_ge_of_orders hqs0 hqM hp0 hpp fun _ _ _ ↦ hbs),
        h₂.of_profile_le hP (exists_order_ge_of_orders hqs0 hqM hp0 hpp fun _ _ _ ↦ hbs),
        h₃.of_profile_le hP (exists_order_ge_of_orders hqs0 hqM hp0 hpp fun _ _ _ ↦ hb1),
        h₄.of_profile_le hP (exists_order_ge_of_orders hqs0 hqM hp0 hpp fun _ _ _ ↦ hbs), hae⟩,
        𝔇', fun Wr T hR hcen hsc hroot ↦ ?_, hae'⟩
      refine (h₅ Wr T hR hcen hsc hroot).of_profile_le hP
        (exists_order_ge_of_orders hqs0 hqM hp0 hpp fun q hq1 hq2 ↦ ?_)
      have hqt : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hq2
      have hqr : qs * p ≤ q.toReal := (ENNReal.ofReal_le_iff_le_toReal hqt).1 hq1
      have hMs0 : 0 ≤ Ms := hqs0.trans hqM
      rw [ENNReal.toReal_ofReal (mul_nonneg hMs0 (hp0.trans hpp))]
      refine four_pow_mul_ofReal_le ?_
      have hA : Real.sqrt (Ms * max p 2 * γ) ≤ 2 ^ 15 * N * Real.sqrt (q.toReal * γ) :=
        sqrt_le_mul_sqrt_of_le (by
          have : (1 : ℝ) ≤ N := by exact_mod_cast hN
          nlinarith only [this, show (1 : ℝ) ≤ 2 ^ 15 by norm_num]) (by
          have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
          show 2 ^ 14 * N * qs * max p 2 ≤ _
          nlinarith only [mul_le_mul_of_nonneg_left hp2 (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ 14 * N) hqs0),
            mul_le_mul_of_nonneg_left hqr (by positivity : (0 : ℝ) ≤ 2 ^ 15 * N)]) hγ.le
      have hK0 : (0 : ℝ) ≤ K := by positivity
      calc 4 ^ D * (Ca * Real.sqrt (Ms * max p 2 * γ))
          ≤ 4 ^ D * (Ca * (2 ^ 15 * N * Real.sqrt (q.toReal * γ))) := by gcongr
        _ = K * Ca * Real.sqrt (q.toReal * γ) := by rw [hK]; ring
        _ ≤ K * Cm * Real.sqrt (q.toReal * γ) := by gcongr
    · obtain ⟨⟨Θ, Bm, hΘ, hBm, hSlin⟩, hnorm, K', G, Y, bnd, Y₂, hK', hG, hY, hsum, hY₂, hae⟩ :=
        HB γ (max p 2) (hrng γb hγb') M hM hrot n h3 L' L m hs i v hv
      have hCbCm : Cb ≤ Cm := (le_max_right _ _).trans (le_max_left _ _)
      have hCb0 : 0 ≤ Cb := zero_le_one.trans hCb
      have hK1 : 1 ≤ K := by
        have := one_le_pow₀ (show (1 : ℝ) ≤ 4 by norm_num) (n := D)
        linarith only [hK2, this]
      have hCbK : Cb ≤ K * Cm := hCbCm.trans (le_mul_of_one_le_left (zero_le_one.trans hCm1) hK1)
      have hqs0 : 0 ≤ qs := by positivity
      have hqM : qs ≤ Ms := by
        have : (1 : ℝ) ≤ N := by exact_mod_cast hN
        show qs ≤ 2 ^ 14 * N * qs
        nlinarith only [this, hqs0, show (1 : ℝ) ≤ 2 ^ 14 by norm_num]
      have hgap : (h : ℤ) ≤ L - L' := hs.2.2.2.2.1
      have hLc : (0 : ℝ) ≤ ((L - cr : ℤ) : ℝ) := by
        have : (0 : ℤ) ≤ L - cr := by
          show 0 ≤ L - (L' - h3)
          omega
        exact_mod_cast this
      set X : ℝ := (1 + ((L - cr : ℤ) : ℝ)) * (3 : ℝ) ^ (-(cH * ((L - cr : ℤ) : ℝ))) +
          h * Real.sqrt γ with hXd
      have hX0 : 0 ≤ X := by positivity
      have hh1 : (1 : ℝ) ≤ h := by
        have : 4 ≤ h := by
          show 4 ≤ (blockLength κ M.gamma).toNat
          rw [hMγ]; exact h4
        exact_mod_cast (by omega : 1 ≤ h)
      have hYb : ∀ a, IsAdmissibleAtV M CX δcnt ε₀ s₀ rs Ct p D aStar hs i v hv (Y a)
          (B (4 ^ D * bnd a)) := fun a ↦ (hY a).of_profile_le hP
        (exists_order_ge_of_orders hqs0 hqM hp0 hpp fun _ _ _ ↦ le_rfl)
      refine ⟨⟨Θ, Bm, hΘ, hBm, hSlin⟩, fun q' hq' hq'γ ↦ (hnorm q' hq' hq'γ).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCbK (Real.sqrt_nonneg _))),
        K', G, Y, fun a ↦ 4 ^ D * bnd a, Y₂, hK'.trans (by gcongr), fun a ↦ ⟨(hG a).1, fun q' hq' ↦
          ((hG a).2 q' hq').trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right hCbK (Real.sqrt_nonneg _)))⟩, hYb, ?_, ?_, hae⟩
      · rw [← Finset.mul_sum]
        refine (mul_le_mul' le_rfl hsum).trans (four_pow_mul_ofReal_le ?_)
        have hg : 0 ≤ γ ^ (-(1 / 64 : ℝ)) := Real.rpow_nonneg hγ.le _
        have hhp : (h : ℝ) ^ Cb ≤ (h : ℝ) ^ (K * Cm) := Real.rpow_le_rpow_of_exponent_le hh1 hCbK
        have h0 := four_pow_mul_le_of_le (D := D) hCb0 hCbCm hK2 (Real.sqrt_nonneg _) hs2
        calc 4 ^ D * (Cb * Real.sqrt (max p 2 * γ) * (h : ℝ) ^ Cb * γ ^ (-(1 / 64 : ℝ)))
            = (4 ^ D * (Cb * Real.sqrt (max p 2 * γ))) * (h : ℝ) ^ Cb * γ ^ (-(1 / 64 : ℝ)) := by
              ring
          _ ≤ (K * Cm * Real.sqrt (p * γ)) * (h : ℝ) ^ (K * Cm) * γ ^ (-(1 / 64 : ℝ)) := by
              gcongr
      · refine (hY₂.of_profile_le hP (exists_order_ge_of_orders hqs0 hqM hp0 hpp
          (b' := fun _ ↦ ENNReal.ofReal (Cb * Real.sqrt (max p 2 * γ) * X + Cb * max p 2 * γ))
          (b := fun _ ↦ ENNReal.ofReal (K * Cm * Real.sqrt (p * γ) * X + K * Cm * p * γ))
          fun _ _ _ ↦ four_pow_mul_ofReal_le ?_))
        have h1 := four_pow_mul_le_of_le (D := D) hCb0 hCbCm hK2
          (mul_nonneg (Real.sqrt_nonneg (p * γ)) hX0)
          (show Real.sqrt (max p 2 * γ) * X ≤ 2 * (Real.sqrt (p * γ) * X) by
            nlinarith only [mul_le_mul_of_nonneg_right hs2 hX0])
        have h2 := four_pow_mul_le_of_le (D := D) hCb0 hCbCm hK2 (mul_nonneg hp0 hγ.le)
          (show max p 2 * γ ≤ 2 * (p * γ) by nlinarith only [hp2, hγ])
        nlinarith only [h1, h2]

end AnomalousScaling.TwoLevel
