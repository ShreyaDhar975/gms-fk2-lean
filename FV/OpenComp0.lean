import FV.Open48G
import GMSConeTimes.CondConeLimit

/-!
# FV result 48, component graph property `fvp_g_OpenComp`: interfaces

Proof plan for `fvp_g_OpenComp` (paper l.4570–4661, 4785–4813), with the reference law of
GMSI Cor. 6.8 (`GMS.PS.cone_limit_no_burger`):

* `fvz_Items Xs Zh`: the conclusions (1), (2), (4) of `cone_limit_no_burger` for one sample
  (words `Xs n`, limit path `Zh`).
* `fvz_CMR Z`: the conclusion of `GMS.Imported.CondMaximalRegular` for one path.
* `fvz_RealPts Z α β`: no cone time of `Z` equals `β`, no cone entrance equals `α`.
* `fvz_NLMf Z τ`, `fvz_NLMb Z τ`: `τ` is not a one-sided (right / left) local minimum of either
  coordinate of `Z`.
* `fvz_U θ δ Zh`: the limit block path `s ↦ √θ Zh(-(s ∧ (1-δ))/θ)` (`0` if `Zh` is not
  continuous).
* `fvz_DetConvStmt`: the deterministic mark convergence (block marks of the reference words
  converge to the continuum mark of `fvz_U θ δ Zh`); the reference index is `⌊θ N⌋₊`, the block
  length `N`.
* `fvz_RefGraph p δ θ win`: the reference joint convergence under `μ(· | X(-n,-1)` has no
  burgers`)`, `n = ⌊θ N⌋₊`, of (block path of the history of length `m = ⌊(1-δ)N⌋₊`, block mark),
  to a law carried by the graph of the continuum mark.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set BoundedContinuousFunction
open scoped ENNReal NNReal

noncomputable section

namespace FV

open GMS GMS.PS

/-- Conclusions (1), (2), (4) of `GMS.PS.cone_limit_no_burger` for one sample. -/
def fvz_Items (Xs : ℕ → Seq) (Zh : ℝ → ℝ × ℝ) : Prop :=
  (∀ T : ℝ, TendstoUniformlyOn (fun n => Zfull n (Xs n)) Zh atTop (Icc (-T) 0)) ∧
  (∀ α a β : ℚ, α < a → a < β → β < 0 → ∀ t,
    IsMaximalConeTime (extUp Zh) (Ioo (α : ℝ) β) t →
    (a : ℝ) ∈ Icc (vZ (extUp Zh) t) t →
    Tendsto (fun n => tMax n (Xs n) α β a) atTop (𝓝 t)) ∧
  (∀ (nk : ℕ → ℕ) (ik mk : ℕ → ℤ) (t δ : ℝ), StrictMono nk → (∀ k, ik k ≤ 0) →
    (∀ k, Xs (nk k) (ik k) = .flex) → (∀ k, IsMatch (Xs (nk k)) (mk k) (ik k)) →
    Tendsto (fun k => (ik k : ℝ) / nk k) atTop (𝓝 t) → 0 < δ →
    (∀ᶠ k in atTop, δ ≤ ((ik k - mk k : ℤ) : ℝ) / nk k) →
    IsConeTime (extUp Zh) t ∧
    Tendsto (fun k => (mk k : ℝ) / nk k) atTop (𝓝 (vZ (extUp Zh) t)) ∧
    (IsLeftConeTime (extUp Zh) t → ∀ᶠ k in atTop,
      IsLeftConeTime (Zfull (nk k) (Xs (nk k))) (((ik k - 1 : ℤ) : ℝ) / nk k)) ∧
    (IsRightConeTime (extUp Zh) t → ∀ᶠ k in atTop,
      IsRightConeTime (Zfull (nk k) (Xs (nk k))) (((ik k - 1 : ℤ) : ℝ) / nk k)) ∧
    Tendsto (fun k => uZ (Zfull (nk k) (Xs (nk k))) (((ik k - 1 : ℤ) : ℝ) / nk k))
      atTop (𝓝 (uZ (extUp Zh) t)))

/-- The conclusion of `GMS.Imported.CondMaximalRegular` for one path `Z`. -/
def fvz_CMR (Z : ℝ → ℝ × ℝ) : Prop :=
  (∀ α a β : ℚ, α < a → a < β → β < 0 → ∃ t, IsMaximalConeTime Z (Ioo (α : ℝ) β) t ∧
      (vZ Z t < a ∧ (a : ℝ) < t) ∧
      (∀ t', IsMaximalConeTime Z (Ioo (α : ℝ) β) t' → (a : ℝ) ∈ Icc (vZ Z t') t' → t' = t) ∧
      ∀ ε > 0, ∃ r : ℚ, 0 < r ∧ tauZ Z a r ≤ t ∧ t ≤ tauZ Z a r + ε ∧
        vZ Z (tauZ Z a r) - ε ≤ vZ Z t ∧ vZ Z t ≤ vZ Z (tauZ Z a r)) ∧
    (∀ s, IsConeTime Z s → ∀ q : ℚ, q < 0 → s ≠ q ∧ vZ Z s ≠ q) ∧
    (∀ s s', IsConeTime Z s → IsConeTime Z s' → vZ Z s = vZ Z s' → s = s')

/-- The two real window endpoints are not cone data: no cone time equals `β`, no cone entrance
equals `α`. -/
def fvz_RealPts (Z : ℝ → ℝ × ℝ) (α β : ℝ) : Prop :=
  ∀ s, IsConeTime Z s → s ≠ β ∧ vZ Z s ≠ α

/-- `τ` is not a right local minimum of either coordinate of `Z`. -/
def fvz_NLMf (Z : ℝ → ℝ × ℝ) (τ : ℝ) : Prop :=
  ∀ ε > 0, (∃ r ∈ Ioo τ (τ + ε), (Z r).1 < (Z τ).1) ∧ (∃ r ∈ Ioo τ (τ + ε), (Z r).2 < (Z τ).2)

/-- `τ` is not a left local minimum of either coordinate of `Z`. -/
def fvz_NLMb (Z : ℝ → ℝ × ℝ) (τ : ℝ) : Prop :=
  ∀ ε > 0, (∃ r ∈ Ioo (τ - ε) τ, (Z r).1 < (Z τ).1) ∧ (∃ r ∈ Ioo (τ - ε) τ, (Z r).2 < (Z τ).2)

open Classical in
/-- The limit block path `s ↦ √θ Zh(-(s ∧ (1-δ))/θ)` on `[0,1]` (`0` if `Zh` is not
continuous). -/
def fvz_U (θ δ : ℝ) (Zh : ℝ → ℝ × ℝ) : fvx_E 1 :=
  if h : Continuous Zh then
    ⟨fun s => √θ • Zh (-(min (s : ℝ) (1 - δ)) / θ), by fun_prop⟩
  else 0

/-- **Deterministic mark convergence.** For one sample of the reference coupling (words `Xs n`
with all `F` identified, limit path `Zh` with the conclusions of `cone_limit_no_burger`, cone
regular, maximally regular, and with the real window endpoints not cone data), the block marks
of `X = τ_1 Xs_{⌊θN⌋}` (block length `N`) in windows `ws_j → win` converge to the continuum mark
of the limit block path `fvz_U θ δ Zh`. The marked point is assumed rational in reference time. -/
def fvz_DetConvStmt : Prop :=
  ∀ (Xs : ℕ → Seq) (Zh : ℝ → ℝ × ℝ) (θ δ : ℝ) (win : ℝ × ℝ × ℝ),
    0 < θ → 0 < δ → δ < 1 → fvt_WinOK win → win.2.1 < 1 - δ →
    (∃ q : ℚ, (q : ℝ) = -win.2.2 / θ) → Continuous Zh →
    (∀ n, (∀ k, Y (Xs n) k ≠ .flex) ∧
      ∀ i, Xs n i = .flex → ∃ m, phi (Xs n) i = some m ∧ IsMatch (Xs n) m i) →
    fvz_Items Xs Zh → ConeReg (extUp Zh) → fvz_CMR (extUp Zh) →
    fvz_RealPts (extUp Zh) (-win.2.1 / θ) (-win.1 / θ) →
    ∀ (N : ℕ → ℕ) (ws : ℕ → ℝ × ℝ × ℝ), Tendsto N atTop atTop → Tendsto ws atTop (𝓝 win) →
      Tendsto (fun j => fvp_g_blockMark (N j) (GMS.FS.tr 1 (Xs ⌊θ * N j⌋₊)) (ws j)) atTop
        (𝓝 (fvt_contMark (fvz_U θ δ Zh) win))

/-- **Reference joint convergence, graph form.** Under `μ(· | X(-n,-1)` has no burgers`)`,
`n = ⌊θN⌋₊`, the joint law of the rescaled backwards meander path of the history of length
`m = ⌊(1-δ)N⌋₊` (`fvp_Phi δ (fvp_d_gam m X)`) and the block mark (block length `N`, windows
`ws_j → win`) converges to a fixed law `ρ` carried by the graph of `fvt_contMark · win`. -/
def fvz_RefGraph (p : unitInterval) (δ θ : ℝ) (win : ℝ × ℝ × ℝ) : Prop :=
  ∃ ρ : Measure (fvx_E 1 × (ℝ × ℝ × ℝ)), IsProbabilityMeasure ρ ∧
    ρ {z | z.2 ≠ fvt_contMark z.1 win} = 0 ∧
    ∀ (N : ℕ → ℕ) (ws : ℕ → ℝ × ℝ × ℝ), Tendsto N atTop atTop → Tendsto ws atTop (𝓝 win) →
      ∀ g : fvx_E 1 × (ℝ × ℝ × ℝ) →ᵇ ℝ,
        Tendsto (fun j => (∫ X in fve_B_Jn ⌊θ * N j⌋₊,
            g (fvp_Phi δ (fvp_d_gam (fve_m δ (N j)) X), fvp_g_blockMark (N j) X (ws j)) ∂(mu p)) /
            (mu p (fve_B_Jn ⌊θ * N j⌋₊)).toReal) atTop (𝓝 (∫ z, g z ∂ρ))

end FV
