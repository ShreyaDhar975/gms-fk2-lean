import FV.ConesMaxT

/-!
# FV §16: assertions 4 and 5 of Theorem 1.2 (top file)

Source: `source/finite_volume_proof_reviewed.tex` l.5687–5935.

* `FV/ConesDisc.lean`: discrete link `fvg_disc_link`.
* `FV/ConesMaxC.lean`: continuum maximal cone intervals.
* `FV/ConesMaxD.lean`: marks, `fvg_iMax`, discrete bounds.
* `FV/ConesMaxI.lean`: `fvg_item4`.
* `FV/ConesMaxT.lean`: `fvg_item5`.

`fvg_items45` packages the 4th and 5th conjuncts of `fvg_Items Q Xs (fvg_path f)`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

namespace FV

open GMS GMS.PS GMS.FK2 GMS.XA

/-- Assertions 4 and 5 of Theorem 1.2 (the 4th and 5th conjuncts of `fvg_Items`). -/
theorem fvg_items45 (f : fvx_E 2) {D : Set ℝ} {S : Set (ℝ × ℝ)} {Q : Set ℝ}
    (hR : fvg_Reg (fvg_path f) D S) (hQD : Q ⊆ D) (hRat : ∀ q : ℚ, (q : ℝ) ∈ D)
    (hS : ∀ a ∈ D, ∀ r ∈ D, 0 < a → a < 2 → 0 < r → r < 2 → (a, r) ∈ S)
    (Xs : ℕ → Seq) (hW : ∀ n, Xs n ∈ EmptyEvent n ∧ ∀ k, Y (Xs n) k ≠ .flex)
    (hconv : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 2,
      dist (fvg_Zn n (Xs n) t) (fvg_path f t) < ε)
    (hmk : ∀ w : ℝ × ℝ × ℝ, fvt_WinOK w → 2 * (1 - w.1) ∈ D → 2 * (1 - w.2.1) ∈ D →
      2 * (1 - w.2.2) ∈ D →
      Tendsto (fun n => fvt_flexMark n (Xs n) w) atTop (𝓝 (fvt_contMark (fvg_R f) w))) :
    (∀ b c a : ℝ, b ∈ insert 0 Q → c ∈ insert 2 Q → 0 ≤ b → c ≤ 2 → ¬ (b = 0 ∧ c = 2) →
      a ∈ Q → b < a → a < c →
      (∃! t, fvg_MaxCT (fvg_path f) b c a t) ∧
      ∀ t, fvg_MaxCT (fvg_path f) b c a t →
        Tendsto (fun n => fvg_iMax n (Xs n) b c a / n) atTop (𝓝 t)) ∧
    (∀ a r : ℝ, a ∈ Q → r ∈ Q → a ∈ Ioo (0 : ℝ) 2 → r ∈ Ioo (0 : ℝ) 2 →
      Tendsto (fun n => tauDisc n a r (Xs n)) atTop
        (𝓝 ((fvg_tau (fvg_path f) 2 a r : ℝ) : EReal)) ∧
      fvg_tau (fvg_path f) 2 a r < 2) :=
  ⟨fvg_item4 f hR hQD hRat Xs hW hconv hmk, fvg_item5 f hR hQD hRat hS Xs hW hconv hmk⟩

/-- Sanity check: together with assertions 1–3 this is exactly `fvg_Items`. -/
example (f : fvx_E 2) {D : Set ℝ} {S : Set (ℝ × ℝ)} {Q : Set ℝ}
    (hR : fvg_Reg (fvg_path f) D S) (hQD : Q ⊆ D) (hRat : ∀ q : ℚ, (q : ℝ) ∈ D)
    (hS : ∀ a ∈ D, ∀ r ∈ D, 0 < a → a < 2 → 0 < r → r < 2 → (a, r) ∈ S)
    (Xs : ℕ → Seq) (hW : ∀ n, Xs n ∈ EmptyEvent n ∧ ∀ k, Y (Xs n) k ≠ .flex)
    (hconv : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 2,
      dist (fvg_Zn n (Xs n) t) (fvg_path f t) < ε)
    (hmk : ∀ w : ℝ × ℝ × ℝ, fvt_WinOK w → 2 * (1 - w.1) ∈ D → 2 * (1 - w.2.1) ∈ D →
      2 * (1 - w.2.2) ∈ D →
      Tendsto (fun n => fvt_flexMark n (Xs n) w) atTop (𝓝 (fvt_contMark (fvg_R f) w)))
    (h2 : ∀ t : ℝ, (t ∈ Ioc (0 : ℝ) 2 ∧ (fvg_IsCT (fvg_path f) t ∨ t = 2)) ↔
      ∃ nj tj, fvg_GoodSeq Xs nj tj t)
    (h3 : ∀ nj tj t, fvg_GoodSeq Xs nj tj t →
      Tendsto (fun j => fvg_v (fvg_Zn (nj j) (Xs (nj j))) (tj j)) atTop
        (𝓝 (fvg_v (fvg_path f) t)) ∧
      Tendsto (fun j => fvg_u (fvg_Zn (nj j) (Xs (nj j))) (tj j)) atTop
        (𝓝 (fvg_u (fvg_path f) t)) ∧
      ∀ᶠ j in atTop, ∀ b, fvg_DDir (nj j) (Xs (nj j)) (tj j) b → fvg_Dir (fvg_path f) t b) :
    fvg_Items Q Xs (fvg_path f) :=
  ⟨hconv, h2, h3, (fvg_items45 f hR hQD hRat hS Xs hW hconv hmk).1,
    (fvg_items45 f hR hQD hRat hS Xs hW hconv hmk).2⟩

end FV
