import FV.ShieldRegMoment
import FV.ShieldU2
import FV.ShieldMono

/-!
# FV §7 "Regularizing a shielding time" (l.2651-2943): main results

Files (compile order): `ShieldRegList`, `ShieldRegCore`, `ShieldRegIdent`, `ShieldRegPi`,
`ShieldRegTime`, `ShieldRegStep`, `ShieldRegChain`, `ShieldRegPiT`, `ShieldRegNum`,
`ShieldRegMoment`, `ShieldReg`.

* `fvd_shield_probability` — eq. `shield-probability` (l.2742).
* `fvd_shield_recognition`, `fvd_shield_condLaw`, `fvd_shield_condLaw_stop` — §7.1 (U3).
* `fvd_shield_regularize` — Proposition `shield-regularize` (l.2805).
* `fvd_shield_RN` — Corollary `shield-RN` (l.2903).
* `fvd_shield_inverse` — Corollary `shield-inverse` (l.2924).

Each comes in an `_of` form taking eq. `rw-race` / eq. `rw-gap` / Lemma `shield-tilt`
(`fvd_RaceBound`, `fvd_GapBound`, `fvd_TiltStatement`) as hypotheses, and in a final form where
these are discharged by `fvd_rw_race`, `fvd_rw_gap`, `fvd_shield_tilt`.

Conventions. Conditional laws given an observed finite word `w` are stated cross-multiplied, as
identities between measures of the events `{E, X_{-τ}⋯X_{-1} = w, θ^{-τ}X ∈ B}`. Events `B` of
the unread word are events of `θ^{-τ}X` depending only on its negative coordinates
(`fvd_R_NegDep B`): the coordinates `≥ 0` of `θ^{-τ}X` are the observed letters and the future,
so they cannot be part of "the unread continuation". The paper's "number of cheeseburger orders
decreases by at most `L/2`" is proved in the sharper form `≤ δL`, `δ ≤ 1/4`.
-/

open Sheffield MeasureTheory ProbabilityTheory Set
open Sheffield.Proved.VC (shiftBy)
open scoped Classical ENNReal

noncomputable section

namespace FV

/-! ## eq. `shield-probability` -/

theorem fvd_shield_probability (hSC : GMS.Imported.SheffieldCoupling)
    (hLC : GMS.Imported.LevelCross) (hT : Imported.ReducedWalkTail) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : List Demand,
      c * min 1 (((fvd_cf x : ℝ) + 1) / fvd_o x) ≤ (mu p (fvd_Fm (fvd_o x) x)).toReal :=
  fvd_R_shield_probability p (fvd_rw_race hSC hLC hT hp0 hp)

/-! ## §7.1: recognition and the conditional-law identity -/

/-- **The recognition property** (l.2763): on `{π ≤ j < J}`, `π` is the least `k` with
`a ≤ k`, `h_f(X(-k,-1)) ≥ H` and every cheeseburger of `X(-j,-k-1)` matched to a typed
cheeseburger order of `X(-k,-1)`; hence `π` is determined by `X_{-j}⋯X_{-1}`. -/
theorem fvd_shield_recognition (a H : ℕ) (X : Seq) (hπ : fvd_R_pi a H X < Jtime X) (j : ℕ)
    (hj1 : fvd_R_pi a H X ≤ j) (hj2 : j < Jtime X) :
    (fvd_R_condFin a H X j (fvd_R_pi a H X) ∧ ∀ k < fvd_R_pi a H X, ¬ fvd_R_condFin a H X j k) ∧
      ∀ X' : Seq, fvd_R_pi a H X' ≤ j → j < Jtime X' →
        (∀ i ∈ Finset.Icc (-(j : ℤ)) (-1), X i = X' i) → fvd_R_pi a H X' = fvd_R_pi a H X :=
  ⟨fvd_R_recognition hπ hj1 hj2, fun _ h1 h2 h => (fvd_R_pi_eq_of_agree hj1 hj2 h1 h2 h).symm⟩

/-- **The conditional-law identity at `T_m`** (l.2785): on `{T_m < J}`, given the observed word
`w = X_{-T_m}⋯X_{-1}` (orders `x`), the unread word `θ^{-T_m}X` is a fresh word conditioned on
`F_{o(x)}(x)`. -/
theorem fvd_shield_condLaw (p : unitInterval) (a H m : ℕ) (w : List Sym) {B : Set Seq}
    (hB : MeasurableSet B) (hBd : fvd_R_NegDep B) :
    mu p {X | X ∈ fvd_R_Tlt a H m ∧
        Sheffield.segment X (-(fvd_R_T a H m X : ℤ)) (-1) = w ∧
        shiftBy (-(fvd_R_T a H m X : ℤ)) X ∈ B} *
      mu p (fvd_Fm (fvd_o (reduce w).orders) (reduce w).orders) =
    mu p {X | X ∈ fvd_R_Tlt a H m ∧ Sheffield.segment X (-(fvd_R_T a H m X : ℤ)) (-1) = w} *
      mu p (B ∩ fvd_Fm (fvd_o (reduce w).orders) (reduce w).orders) :=
  fvd_R_identity p (fvd_R_regular_T a H m) w hB hBd

/-- **The stopping-index version** (l.2799): `k*` = first `k ≤ K` such that `stop k` holds for
the word observed at `T_{ms k}` (else `K`), `τ = T_{ms(k*)}`, on
`E_K = {π < J, ms K < o(X(-π,-1))}` (all `T_{ms k}`, `k ≤ K`, precede `J`). -/
theorem fvd_shield_condLaw_stop (p : unitInterval) (a H K : ℕ) (ms : ℕ → ℕ) (hms : Monotone ms)
    (stop : ℕ → List Demand → Prop) (w : List Sym) {B : Set Seq}
    (hB : MeasurableSet B) (hBd : fvd_R_NegDep B) :
    mu p (fvd_R_EwB (fvd_R_EK a H K ms) (fvd_R_tau a H K ms stop) w B) *
      mu p (fvd_Fm (fvd_o (reduce w).orders) (reduce w).orders) =
    mu p (fvd_R_Ew (fvd_R_EK a H K ms) (fvd_R_tau a H K ms stop) w) *
      mu p (B ∩ fvd_Fm (fvd_o (reduce w).orders) (reduce w).orders) :=
  fvd_R_identity p (fvd_R_regular_stop a H K ms hms stop) w hB hBd

/-! ## Proposition `shield-regularize` -/

/-- The conclusions (1)-(4) of Proposition `shield-regularize` for a time `πt`, with
`π = fvd_R_pi a H`. -/
def fvd_R_IsRegularized (p : unitInterval) (a H : ℕ) (ε₂ : ℝ) (L : ℕ) (C M : ℝ)
    (πt : Seq → ℕ) : Prop :=
  -- `π̃ = J` on `{π = J}`
  (∀ X, ¬ fvd_R_pi a H X < Jtime X → πt X = Jtime X) ∧
  -- (1) and (2)
  (∀ X, fvd_R_pi a H X < Jtime X →
    fvd_R_pi a H X ≤ πt X ∧ πt X < Jtime X ∧
    Demand.flex ∉ (window X (-(πt X : ℤ)) (-(fvd_R_pi a H X : ℤ) - 1)).orders ∧
    (fvd_hf (fvd_R_obs X (fvd_R_pi a H X)) : ℝ) ≤ fvd_hf (fvd_R_obs X (πt X)) + ε₂ * L ∧
    ((fvd_R_obs X (fvd_R_pi a H X)).count (.ord .H) : ℝ) ≤
      (fvd_R_obs X (πt X)).count (.ord .H) + ε₂ * L ∧
    ((fvd_R_obs X (fvd_R_pi a H X)).count (.ord .C) : ℝ) ≤
      (fvd_R_obs X (πt X)).count (.ord .C) + L / 2) ∧
  -- (3): regularity and the conditional-law identity
  fvd_R_Regular {X | fvd_R_pi a H X < Jtime X} πt ∧
  (∀ (w : List Sym) (B : Set Seq), MeasurableSet B → fvd_R_NegDep B →
    mu p (fvd_R_EwB {X | fvd_R_pi a H X < Jtime X} πt w B) *
        mu p (fvd_Fm (fvd_o (reduce w).orders) (reduce w).orders) =
      mu p (fvd_R_Ew {X | fvd_R_pi a H X < Jtime X} πt w) *
        mu p (B ∩ fvd_Fm (fvd_o (reduce w).orders) (reduce w).orders)) ∧
  -- (4): small final buffer, given the word at `π`
  (∀ ζ : ℝ, 1 / (L : ℝ) ≤ ζ → ∀ w : List Sym,
    (mu p {X | X ∈ fvd_R_G a H w ∧ (fvd_cf (fvd_R_obs X (πt X)) : ℝ) ≤ ζ * L}).toReal ≤
      C * ζ ^ M * (mu p (fvd_R_G a H w)).toReal)

/-- **Proposition `shield-regularize`** (l.2805), from eq. `rw-race`, eq. `rw-gap` and
Lemma `shield-tilt`. `C` and `L₀` depend only on `p, ε₁, ε₂, M`; `a` is arbitrary,
`H = ⌈ε₁L⌉`. -/
theorem fvd_shield_regularize_of (p : unitInterval) (hR : fvd_RaceBound p)
    (hG : fvd_GapBound p) (hT : fvd_TiltStatement p) {ε₁ ε₂ M : ℝ} (h2 : 0 < ε₂)
    (h12 : ε₂ < ε₁) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ a : ℕ, ∃ πt : Seq → ℕ,
      fvd_R_IsRegularized p a ⌈ε₁ * L⌉₊ ε₂ L C M πt := by
  set A : ℕ := ⌈2 * M⌉₊
  have hA : 2 * M ≤ A := Nat.le_ceil _
  set q : ℝ := (1 / 2) ^ A
  have hq : 0 < q := by positivity
  obtain ⟨η, hη, h₀, hgap⟩ := hG q hq
  set b := fvd_R_b ε₂
  set δ := fvd_R_δ η ε₂
  have hb0 : 0 < b := lt_min (by linarith) (by norm_num)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ4 : δ ≤ 1 / 4 := min_le_left _ _
  set C := (2 / δ) ^ M + (4 / δ) ^ A + (2 / b) ^ A
  have hC1 : 0 ≤ (2 / δ) ^ M := by positivity
  have hC2 : 0 ≤ (4 / δ) ^ A := by positivity
  have hC3 : 0 ≤ (2 / b) ^ A := by positivity
  obtain ⟨L₀, hL₀⟩ := fvd_R_params h2 h12 hη h₀
  refine ⟨C, by positivity, L₀, fun L hL a => ?_⟩
  obtain ⟨hL1, hgood, hKL, hmk⟩ := hL₀ L hL
  set H := ⌈ε₁ * L⌉₊
  set K := fvd_R_K b L
  have hK := hgood.1
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  refine ⟨fvd_R_piT a H b δ L K, fun X hX => by simp only [fvd_R_piT, if_neg hX],
    fun X hX => ?_, fvd_R_piT_regular hK, fun w B hB hBd =>
      fvd_R_identity p (fvd_R_piT_regular hK) w hB hBd, fun ζ hζ w => ?_⟩
  · obtain ⟨p1, p2, p3, p4, p5, p6⟩ := fvd_R_piT_props (a := a) (δ := δ) hK hδ0.le hX
    have p4' : (fvd_hf (fvd_R_obs X (fvd_R_pi a H X)) : ℝ) ≤
        fvd_hf (fvd_R_obs X (fvd_R_piT a H b δ L K X)) + fvd_R_mk b L K := by exact_mod_cast p4
    have p5' : ((fvd_R_obs X (fvd_R_pi a H X)).count (.ord .H) : ℝ) ≤
        (fvd_R_obs X (fvd_R_piT a H b δ L K X)).count (.ord .H) + fvd_R_mk b L K := by
      exact_mod_cast p5
    refine ⟨p1, p2, p3, by linarith, by linarith, ?_⟩
    have : δ * L ≤ L / 2 := by nlinarith
    linarith
  · have hsubG : {X | X ∈ fvd_R_G a H w ∧ (fvd_cf (fvd_R_obs X (fvd_R_piT a H b δ L K X)) : ℝ) ≤
        ζ * L} ⊆ fvd_R_G a H w := fun X h => h.1
    have hζ0 : 0 < ζ := lt_of_lt_of_le (by positivity) hζ
    have hGn : 0 ≤ (mu p (fvd_R_G a H w)).toReal := ENNReal.toReal_nonneg
    have hzM : 0 ≤ ζ ^ M := by positivity
    rcases fvd_R_analytic hM hA hδ0 (by linarith) hb0 hL1 hKL hζ with h | ⟨k, hk, hζk, hqk⟩
    · calc _ ≤ (mu p (fvd_R_G a H w)).toReal :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsubG)
        _ ≤ (2 / δ) ^ M * ζ ^ M * (mu p (fvd_R_G a H w)).toReal := le_mul_of_one_le_left hGn h
        _ ≤ C * ζ ^ M * (mu p (fvd_R_G a H w)).toReal := by
            apply mul_le_mul_of_nonneg_right _ hGn
            rw [← Real.mul_rpow (by positivity) hζ0.le] at h ⊢
            have : (2 / δ) ^ M * ζ ^ M ≤ C * ζ ^ M :=
              mul_le_mul_of_nonneg_right (by linarith) hzM
            rwa [Real.mul_rpow (by positivity) hζ0.le]
    · have hsub := fvd_R_small_sub (a := a) (H := H) (b := b) (K := K) hδ0 hL1 w hk hζk
      have hch := fvd_R_chain (a := a) (H := H) (b := b) (δ := δ) (L := L) (K := K) p hT hR
        hgap hgood w k hk
      have h1 : (mu p {X | X ∈ fvd_R_G a H w ∧
          (fvd_cf (fvd_R_obs X (fvd_R_piT a H b δ L K X)) : ℝ) ≤ ζ * L}).toReal ≤
          q ^ k * (mu p (fvd_R_G a H w)).toReal := by
        have := (measure_mono hsub).trans hch
        have := ENNReal.toReal_mono (by
          exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (measure_ne_top _ _))
          this
        rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hq.le] at this
      calc _ ≤ q ^ k * (mu p (fvd_R_G a H w)).toReal := h1
        _ ≤ ((4 / δ) ^ A + (2 / b) ^ A) * ζ ^ M * (mu p (fvd_R_G a H w)).toReal :=
            mul_le_mul_of_nonneg_right hqk hGn
        _ ≤ C * ζ ^ M * (mu p (fvd_R_G a H w)).toReal := by
            apply mul_le_mul_of_nonneg_right _ hGn
            apply mul_le_mul_of_nonneg_right _ hzM
            linarith

/-- **Proposition `shield-regularize`** (l.2805) for `p ∈ (0,1/2)`. Premises: those of
eq. `rw-race`/eq. `rw-gap` (`GMS.Imported.SheffieldCoupling`, `GMS.Imported.LevelCross`,
`FV.Imported.ReducedWalkTail`, `FV.Imported.HarrisProduct`, `FV.fvd_BrownianGapPos`). -/
theorem fvd_shield_regularize (hSC : GMS.Imported.SheffieldCoupling)
    (hLC : GMS.Imported.LevelCross) (hT : Imported.ReducedWalkTail)
    (hH : Imported.HarrisProduct) (hGap : fvd_BrownianGapPos) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) {ε₁ ε₂ M : ℝ} (h2 : 0 < ε₂)
    (h12 : ε₂ < ε₁) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ a : ℕ, ∃ πt : Seq → ℕ,
      fvd_R_IsRegularized p a ⌈ε₁ * L⌉₊ ε₂ L C M πt :=
  fvd_shield_regularize_of p (fvd_rw_race hSC hLC hT hp0 hp)
    (fvd_rw_gap hSC hLC hT hH hGap hp0 hp) (fvd_shield_tilt p) h2 h12 hM

/-! ## Corollary `shield-RN` -/

/-- **Corollary `shield-RN`** (l.2903). (a) word level: for every order word `x` and event `B`,
`P[B ∩ F] ≤ C max{1, o(x)/(c_f(x)+1)} P[B] P[F]`, `F = F_{o(x)}(x)`. (b) For every regular pair
`(E, τ)` — e.g. `({π < J}, π̃)` of Proposition `shield-regularize` — and observed word `w`,
`μ{E, X_{-τ}⋯X_{-1} = w, θ^{-τ}X ∈ B} ≤ C max{1, o(x)/(c_f(x)+1)} μ(B) μ{E, X_{-τ}⋯X_{-1} = w}`. -/
theorem fvd_shield_RN (hSC : GMS.Imported.SheffieldCoupling)
    (hLC : GMS.Imported.LevelCross) (hT : Imported.ReducedWalkTail) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (x : List Demand) (B : Set Seq),
        (mu p (B ∩ fvd_Fm (fvd_o x) x)).toReal ≤
          C * max 1 ((fvd_o x : ℝ) / (fvd_cf x + 1)) * (mu p B).toReal *
            (mu p (fvd_Fm (fvd_o x) x)).toReal) ∧
      ∀ (E : Set Seq) (τ : Seq → ℕ), fvd_R_Regular E τ →
        ∀ (w : List Sym) (B : Set Seq), MeasurableSet B → fvd_R_NegDep B →
          (mu p (fvd_R_EwB E τ w B)).toReal ≤
            C * max 1 ((fvd_o (reduce w).orders : ℝ) / (fvd_cf (reduce w).orders + 1)) *
              (mu p B).toReal * (mu p (fvd_R_Ew E τ w)).toReal := by
  have hR := fvd_rw_race hSC hLC hT hp0 hp
  obtain ⟨C₁, hC₁, h₁⟩ := fvd_R_RN_word p hR
  obtain ⟨C₂, hC₂, h₂⟩ := fvd_R_RN p hR
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, fun x B => (h₁ x B).trans ?_,
    fun E τ hE w B hB hBd => (h₂ E τ hE w B hB hBd).trans ?_⟩
  · have : 0 ≤ max 1 ((fvd_o x : ℝ) / (fvd_cf x + 1)) := le_trans zero_le_one (le_max_left _ _)
    have h1 : 0 ≤ (mu p B).toReal := ENNReal.toReal_nonneg
    have h2 : 0 ≤ (mu p (fvd_Fm (fvd_o x) x)).toReal := ENNReal.toReal_nonneg
    gcongr; exact le_max_left _ _
  · have : 0 ≤ max 1 ((fvd_o (reduce w).orders : ℝ) / (fvd_cf (reduce w).orders + 1)) :=
      le_trans zero_le_one (le_max_left _ _)
    have h1 : 0 ≤ (mu p B).toReal := ENNReal.toReal_nonneg
    have h2 : 0 ≤ (mu p (fvd_R_Ew E τ w)).toReal := ENNReal.toReal_nonneg
    gcongr; exact le_max_right _ _

/-! ## Corollary `shield-inverse` -/

/-- **Corollary `shield-inverse`** (l.2924), from the three estimates: for `s > 0` take
`M = s + 1` in Proposition `shield-regularize`; then uniformly over the observed word `w` at
`π < J`, `E[(L/(c_f(X(-π̃,-1))+1))^s ; π < J, X_{-π}⋯X_{-1} = w] ≤ C_s μ{π < J, X_{-π}⋯X_{-1} = w}`. -/
theorem fvd_shield_inverse_of (p : unitInterval) (hR : fvd_RaceBound p)
    (hG : fvd_GapBound p) (hT : fvd_TiltStatement p) {ε₁ ε₂ : ℝ} (h2 : 0 < ε₂)
    (h12 : ε₂ < ε₁) {s : ℝ} (hs : 0 < s) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ a : ℕ, ∃ πt : Seq → ℕ,
      (∃ C : ℝ, fvd_R_IsRegularized p a ⌈ε₁ * L⌉₊ ε₂ L C (s + 1) πt) ∧
      ∀ w : List Sym,
        ∫⁻ X, (fvd_R_G a ⌈ε₁ * L⌉₊ w).indicator
            (fun X => ENNReal.ofReal (((L : ℝ) / (fvd_cf (fvd_R_obs X (πt X)) + 1)) ^ s)) X ∂(mu p) ≤
          ENNReal.ofReal Cs * mu p (fvd_R_G a ⌈ε₁ * L⌉₊ w) := by
  obtain ⟨C, hC, L₀, hL₀⟩ := fvd_shield_regularize_of p hR hG hT h2 h12 (by linarith : 0 < s + 1)
  refine ⟨1 + 2 ^ (s + 1) * C, by positivity, max L₀ 1, fun L hL a => ?_⟩
  obtain ⟨πt, hπt⟩ := hL₀ L (le_trans (le_max_left _ _) hL) a
  refine ⟨πt, ⟨C, hπt⟩, fun w => ?_⟩
  exact fvd_R_moment (mu p) hs hC.le (le_trans (le_max_right _ _) hL) _
    (fun X => fvd_cf (fvd_R_obs X (πt X))) (fun ζ hζ => hπt.2.2.2.2 ζ hζ w)

/-- **Corollary `shield-inverse`** (l.2924) for `p ∈ (0,1/2)`, with the premises of
Proposition `shield-regularize`. -/
theorem fvd_shield_inverse (hSC : GMS.Imported.SheffieldCoupling)
    (hLC : GMS.Imported.LevelCross) (hT : Imported.ReducedWalkTail)
    (hH : Imported.HarrisProduct) (hGap : fvd_BrownianGapPos) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) {ε₁ ε₂ : ℝ} (h2 : 0 < ε₂)
    (h12 : ε₂ < ε₁) {s : ℝ} (hs : 0 < s) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ a : ℕ, ∃ πt : Seq → ℕ,
      (∃ C : ℝ, fvd_R_IsRegularized p a ⌈ε₁ * L⌉₊ ε₂ L C (s + 1) πt) ∧
      ∀ w : List Sym,
        ∫⁻ X, (fvd_R_G a ⌈ε₁ * L⌉₊ w).indicator
            (fun X => ENNReal.ofReal (((L : ℝ) / (fvd_cf (fvd_R_obs X (πt X)) + 1)) ^ s)) X ∂(mu p) ≤
          ENNReal.ofReal Cs * mu p (fvd_R_G a ⌈ε₁ * L⌉₊ w) :=
  fvd_shield_inverse_of p (fvd_rw_race hSC hLC hT hp0 hp)
    (fvd_rw_gap hSC hLC hT hH hGap hp0 hp) (fvd_shield_tilt p) h2 h12 hs

end FV
