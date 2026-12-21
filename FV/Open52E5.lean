import FV.Open52E4

/-!
# FV §15 (`fvf_Core52`), part E5: the test functional on the regular event

`fvqe_Xi_eq`: on a cell of the regular event (no unresolved flexible order), the integrand of
`eq:bi-integrated` evaluated on `Zⁿ` equals `Φ(θ, win(bp))` with `θ = fvqc_theta`, by the path
identity `fvqc_path_identity` (the time conditions of `Sθ` put `[a, c]` inside the selected
interval).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

noncomputable section

namespace FV

open GMS GMS.FK2 Sheffield

variable {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)

/-- The integrand of `eq:bi-integrated` as a functional of the path on `[0, 2]`. -/
def fvqe_XiP {j : ℕ} (τ : Fin (j + 1) → ℝ) (a c : ℝ) (F : (Fin (j + 1) → ℝ × ℝ) →ᵇ ℝ)
    (g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (f : fvx_E 2) : ℝ :=
  fvqe_Xi0 hp0 hp1 τ a c F g (fun i => fvx_ev two_pos (τ i) f) (fvx_ev two_pos a f)
    (fvx_ev two_pos c f)

lemma fvqe_XiP_cont (hCK : Imported.WedgeKernelCK) {j : ℕ} {τ : Fin (j + 1) → ℝ}
    (hτ : StrictMono τ) {a c : ℝ} (ha : a < τ 0) (hc : τ (Fin.last j) < c)
    (F : (Fin (j + 1) → ℝ × ℝ) →ᵇ ℝ) {g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hg : Continuous g)
    (hgs : tsupport g ⊆ fvqe_D ×ˢ fvqe_D) : Continuous (fvqe_XiP hp0 hp1 τ a c F g) := by
  have h := fvqe_Xi0_cont hp0 hp1 hCK hτ ha hc F hg hgs
  have hin : Continuous (fun f : fvx_E 2 => ((fun i => fvx_ev two_pos (τ i) f),
      fvx_ev two_pos a f, fvx_ev two_pos c f)) :=
    (continuous_pi fun i => fvx_ev_continuous two_pos _).prodMk
      ((fvx_ev_continuous two_pos _).prodMk (fvx_ev_continuous two_pos _))
  exact (h.comp hin).congr fun f => rfl

lemma fvqe_ev_Zn2 {n : ℕ} {X : Seq} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 2) :
    fvx_ev two_pos s (fvf_Zn2 n X) = fvf_Zn2 n X ⟨s, hs⟩ := by
  simp only [fvx_ev, projIcc_of_mem _ hs]

/-- **The test functional on a cell of the regular event.** -/
theorem fvqe_Xi_eq {n : ℕ} (hn : 1 ≤ n) {j : ℕ} {τ : Fin (j + 1) → ℝ} (hτ : StrictMono τ)
    {a c : ℝ} (ha0 : 0 < a) (hc2 : c < 2) (ha : a < τ 0) (hc : τ (Fin.last j) < c)
    (F : (Fin (j + 1) → ℝ × ℝ) →ᵇ ℝ) (g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ)
    {win : ℝ × ℝ × ℝ} {t R b α ν bl lmin : ℝ} {K₀ : Set (ℝ × ℝ)} {Sθ : Set fvqc_Θ}
    (ht2 : t < 1) (hl : 0 < lmin)
    (hSθ : ∀ θ ∈ Sθ, lmin ≤ θ.2.1 ∧ 1 - t < (θ.2.2.1 - c) / θ.2.1 ∧ (θ.2.2.1 - a) / θ.2.1 < t)
    {h : Bool} {a' b' : ℤ} {l : ℕ} {X : Seq} (hNF : ∀ k, Y X k ≠ .flex)
    (hX : X ∈ fvqc_RegCell n win t R b α ν Sθ K₀ bl h a' b' l) :
    fvqe_XiP hp0 hp1 τ a c F g (fvf_Zn2 n X) =
      fvqe_Phi hp0 hp1 τ a c F g t lmin (fvqc_theta n h a' b' X)
        (fvq_win (1 - t) (fvq_bp (b' - a').toNat (fvqc_emb h b' X))) := by
  obtain ⟨hS, -, hθ, hAX, -, -, -⟩ := hX
  have hab : a' < b' := (fvqc_sel_props hS).2.2.1.1
  have hθS : fvqc_theta n h a' b' X ∈ Sθ := by
    rw [fvqc_theta_eq_thetaE hab hAX.1.1 hNF]; exact hθ
  obtain ⟨hlam, h1, h2⟩ := hSθ _ hθS
  have hac : a < c := ha.trans_le ((hτ.monotone (Fin.zero_le _)).trans_lt hc).le
  rw [fvqe_Phi_win hp0 hp1 τ hτ ha hc F g ht2 hl hlam h1 h2]
  -- the time window
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hκ : (fvqc_theta n h a' b' X).2.2.1 = ((b' : ℝ) - 1) / n := rfl
  have hlam' : (fvqc_theta n h a' b' X).2.1 = ((b' : ℝ) - a') / n := rfl
  have hlam0 : 0 < (fvqc_theta n h a' b' X).2.1 := hl.trans_le hlam
  have hκc : c < ((b' : ℝ) - 1) / n := by
    have : 0 < ((fvqc_theta n h a' b' X).2.2.1 - c) / (fvqc_theta n h a' b' X).2.1 := by
      linarith
    rw [← hκ]
    have := (div_pos_iff_of_pos_right hlam0).1 this
    linarith
  have hκa : ((a' : ℝ) - 1) / n < a := by
    have h3 : (fvqc_theta n h a' b' X).2.2.1 - a < (fvqc_theta n h a' b' X).2.1 := by
      have := (div_lt_iff₀ hlam0).1 (h2.trans ht2)
      linarith
    rw [hκ, hlam'] at h3
    have e : ((a' : ℝ) - 1) / n = ((b' : ℝ) - 1) / n - ((b' : ℝ) - a') / n := by ring
    rw [e]; linarith
  have key : ∀ s, a ≤ s → s ≤ c → fvx_ev two_pos s (fvf_Zn2 n X) =
      (fvqc_theta n h a' b' X).1 + Real.sqrt (fvqc_theta n h a' b' X).2.1 •
        fvqc_sig (fvqc_theta n h a' b' X).2.2.2 (fvq_bp (b' - a').toNat (fvqc_emb h b' X)
          (((fvqc_theta n h a' b' X).2.2.1 - s) / (fvqc_theta n h a' b' X).2.1)) := by
    intro s hs1 hs2
    have hs : s ∈ Icc (0 : ℝ) 2 := ⟨by linarith, by linarith⟩
    rw [fvqe_ev_Zn2 hs]
    exact fvqc_path_identity hn hNF h hab hs (by linarith) (by linarith)
  unfold fvqe_XiP
  rw [key a le_rfl hac.le, key c hac.le le_rfl]
  congr 1
  funext i
  exact key (τ i) (ha.trans_le (hτ.monotone (Fin.zero_le _))).le
    ((hτ.monotone (Fin.le_last _)).trans hc.le)

end FV
