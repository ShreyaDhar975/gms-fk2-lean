import FV.Open52F2

/-!
# FV §15 (`fvf_Core52`), part F3: (C-IV-b) discrete passage identities

For a word `X ∈ Ê_M^ℓ` (`fvf_hatE`), the discrete conditions of `A_M^ℓ` are expressed through
the continuum passage functionals `sPass`, `rPass` of `FV/Deterministic.lean` applied to the
step paths `r ↦ M^{-1/2} H_{κ(r)}`, `r ↦ M^{-1/2} C_{κ(r)}`, with two index functions:
* `fvqf_iF M r = ⌊rM⌋` (used for the barrier and the terminal passage `ρ`);
* `fvqf_iC M m t r = min ⌈rM⌉ m` for `r ≤ t`, `⌊rM⌋` otherwise (used for the early passage `σ`).

* `fvqf_barrier`: barrier `2(k+1)/√M < u` on `[1-t,t]` gives `2k+2 ≤ H_j` on `[⌊(1-t)M⌋, m]`.
* `fvqf_sPass_eq`: `v(sPass) = C_{σ-1}/√M` (`σ = fvf_sigma`).
* `fvqf_rho_spec`, `fvqf_rPass_eq`: `ρ < M` and `rPass = max t (ρ/M)` with `⌊rPass·M⌋ = ρ`.
* `fvqf_cB_terminal` (running-maximum identity): the terminal cheeseburger count is bounded by
  the transverse drawdown after `ρ` plus `2(F + 1)`.
-/

open Sheffield Sheffield.Proved MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.XA

/-- Floor index. -/
def fvqf_iF (M : ℕ) (r : ℝ) : ℕ := ⌊r * M⌋₊

/-- Early index: `min ⌈rM⌉ m` before `t`, floor after. -/
def fvqf_iC (M m : ℕ) (t r : ℝ) : ℕ := if r ≤ t then min ⌈r * M⌉₊ m else ⌊r * M⌋₊

/-- The step path `r ↦ M^{-1/2} (H, C)_{κ(r)}`. -/
def fvqf_sp (X : Seq) (M : ℕ) (κ : ℝ → ℕ) (r : ℝ) : ℝ × ℝ :=
  (Real.sqrt (M : ℝ))⁻¹ • fvqb_T X (κ r)

lemma fvqf_sp_fst (X : Seq) (M : ℕ) (κ : ℝ → ℕ) (r : ℝ) :
    (fvqf_sp X M κ r).1 = (fvf_H X (κ r) : ℝ) / Real.sqrt M := by
  simp [fvqf_sp, fvqb_T, div_eq_inv_mul]

lemma fvqf_sp_snd (X : Seq) (M : ℕ) (κ : ℝ → ℕ) (r : ℝ) :
    (fvqf_sp X M κ r).2 = (fvf_C X (κ r) : ℝ) / Real.sqrt M := by
  simp [fvqf_sp, fvqb_T, div_eq_inv_mul]

section Index

lemma fvqf_iF_spec {M : ℕ} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    fvqf_iF M r ≤ M ∧ |(fvqf_iF M r : ℝ) - r * M| ≤ 1 := by
  have h0 : 0 ≤ r * M := mul_nonneg hr.1 (Nat.cast_nonneg _)
  have h1 : r * M ≤ M := mul_le_of_le_one_left (Nat.cast_nonneg _) hr.2
  refine ⟨Nat.floor_le_of_le h1, ?_⟩
  have a1 := Nat.floor_le h0
  have a2 := Nat.lt_floor_add_one (r * M)
  rw [fvqf_iF, abs_le]; constructor <;> linarith

lemma fvqf_iC_spec {M : ℕ} {t r : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hr : r ∈ Icc (0 : ℝ) 1) :
    fvqf_iC M (fvf_m M t) t r ≤ M ∧ |(fvqf_iC M (fvf_m M t) t r : ℝ) - r * M| ≤ 1 := by
  have h0 : 0 ≤ r * M := mul_nonneg hr.1 (Nat.cast_nonneg _)
  have h1 : r * M ≤ M := mul_le_of_le_one_left (Nat.cast_nonneg _) hr.2
  unfold fvqf_iC
  split_ifs with hrt
  · have htM0 : 0 ≤ t * M := mul_nonneg ht0 (Nat.cast_nonneg _)
    have hm := Nat.floor_le htM0
    have hm' := Nat.lt_floor_add_one (t * M)
    have hmM : fvf_m M t ≤ M := Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) ht1)
    have hrtM : r * M ≤ t * M := mul_le_mul_of_nonneg_right hrt (Nat.cast_nonneg _)
    refine ⟨(min_le_right _ _).trans hmM, ?_⟩
    have c1 := Nat.le_ceil (r * M)
    have c2 := Nat.ceil_lt_add_one h0
    rcases le_total ⌈r * M⌉₊ (fvf_m M t) with hle | hle
    · rw [min_eq_left hle, abs_le]; constructor <;> linarith
    · rw [min_eq_right hle, abs_le]
      have : (fvf_m M t : ℝ) ≤ ⌈r * M⌉₊ := by exact_mod_cast hle
      unfold fvf_m at this ⊢
      constructor <;> linarith
  · exact fvqf_iF_spec hr

end Index

section Passage

variable {X : Seq} {M l : ℕ}

/-- **Barrier.** -/
lemma fvqf_barrier {t : ℝ} (ht : 1 / 2 ≤ t) (hM : 1 ≤ M) {k : ℕ}
    (hbar : ∀ r ∈ Icc (1 - t) t,
      2 * (((k + 1 : ℕ) : ℝ) / Real.sqrt M) < (fvqf_sp X M (fvqf_iF M) r).1) :
    ∀ j, ⌊(1 - t) * M⌋₊ ≤ j → j ≤ fvf_m M t → 2 * k + 2 ≤ fvf_H X j := by
  intro j hj1 hj2
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hsM : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.2 hM0
  have hjt : (j : ℝ) / M ≤ t := by
    rw [div_le_iff₀ hM0]
    have : (j : ℝ) ≤ fvf_m M t := by exact_mod_cast hj2
    exact this.trans (Nat.floor_le (by positivity))
  set r := max ((j : ℝ) / M) (1 - t) with hr
  have hrI : r ∈ Icc (1 - t) t := ⟨le_max_right _ _, max_le hjt (by linarith)⟩
  have hidx : fvqf_iF M r = j := by
    unfold fvqf_iF
    rcases le_total (1 - t) ((j : ℝ) / M) with h | h
    · rw [hr, max_eq_left h, div_mul_cancel₀ _ hM0.ne', Nat.floor_natCast]
    · rw [hr, max_eq_right h]
      refine le_antisymm hj1 (Nat.le_floor ?_)
      have := (div_le_iff₀ hM0).1 h
      linarith
  have := hbar r hrI
  rw [fvqf_sp_fst, hidx, mul_div_assoc', div_lt_div_iff_of_pos_right hsM] at this
  have : (2 * k + 2 : ℝ) < fvf_H X j := by push_cast at this; linarith
  exact_mod_cast this.le

lemma fvqf_le_iff_H {κ : ℝ → ℕ} (hM : 1 ≤ M) (k : ℕ) (r : ℝ) :
    (fvqf_sp X M κ r).1 ≤ (k : ℝ) / Real.sqrt M ↔ fvf_H X (κ r) ≤ k := by
  have hsM : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hM)
  rw [fvqf_sp_fst, div_le_div_iff_of_pos_right hsM, Nat.cast_le]

/-- **Early passage**: `v(sPass) = C_{σ-1}/√M`. -/
lemma fvqf_sPass_eq {t : ℝ} (ht0 : 0 ≤ t) (hM : 1 ≤ M) (k : ℕ) :
    (fvqf_sp X M (fvqf_iC M (fvf_m M t) t)
      (sPass (fun r => (fvqf_sp X M (fvqf_iC M (fvf_m M t) t) r).1) t
        ((k : ℝ) / Real.sqrt M))).2 =
      (fvf_C X (fvf_sigma X (fvf_m M t) k - 1) : ℝ) / Real.sqrt M ∧
    sPass (fun r => (fvqf_sp X M (fvqf_iC M (fvf_m M t) t) r).1) t ((k : ℝ) / Real.sqrt M) ∈
      passSetS (fun r => (fvqf_sp X M (fvqf_iC M (fvf_m M t) t) r).1) t
        ((k : ℝ) / Real.sqrt M) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  set m := fvf_m M t with hm
  set js := Nat.findGreatest (fun j => fvf_H X j ≤ k) m with hjs
  have hsig : fvf_sigma X m k - 1 = js := by simp [fvf_sigma, hjs]
  have hjsm : js ≤ m := Nat.findGreatest_le m
  have hjsH : fvf_H X js ≤ k := Nat.findGreatest_spec (P := fun j => fvf_H X j ≤ k)
    (Nat.zero_le m) (show fvf_H X 0 ≤ k by rw [fvf_H_zero]; exact Nat.zero_le _)
  have hmt : (m : ℝ) ≤ t * M := Nat.floor_le (by positivity)
  have hjst : (js : ℝ) / M ≤ t := by
    rw [div_le_iff₀ hM0]; exact (by exact_mod_cast hjsm : (js : ℝ) ≤ m).trans hmt
  set rs : ℝ := if js = m then t else (js : ℝ) / M with hrs
  have hrst : rs ≤ t := by rw [hrs]; split_ifs <;> [exact le_rfl; exact hjst]
  have hidx : fvqf_iC M m t rs = js := by
    unfold fvqf_iC
    rw [if_pos hrst, hrs]
    split_ifs with h
    · rw [h]; exact min_eq_right (Nat.floor_le_ceil _)
    · rw [div_mul_cancel₀ _ hM0.ne', Nat.ceil_natCast]; exact min_eq_left hjsm
  have hgr : IsGreatest (passSetS (fun r => (fvqf_sp X M (fvqf_iC M m t) r).1) t
      ((k : ℝ) / Real.sqrt M)) rs := by
    refine ⟨⟨⟨?_, hrst⟩, ?_⟩, ?_⟩
    · rw [hrs]; split_ifs <;> positivity
    · simp only [mem_preimage, mem_Iic]
      rw [fvqf_le_iff_H hM, hidx]; exact hjsH
    · rintro r ⟨⟨hr0, hrt⟩, hr⟩
      simp only [mem_preimage, mem_Iic] at hr
      rw [fvqf_le_iff_H hM] at hr
      unfold fvqf_iC at hr
      rw [if_pos hrt] at hr
      have hle := Nat.le_findGreatest (P := fun j => fvf_H X j ≤ k) (min_le_right _ _) hr
      rw [← hjs] at hle
      rw [hrs]
      split_ifs with h
      · exact hrt
      · have hlt : js < m := lt_of_le_of_ne hjsm h
        have hc : ⌈r * M⌉₊ ≤ js := by
          rcases le_total ⌈r * M⌉₊ m with h1 | h1
          · rwa [min_eq_left h1] at hle
          · rw [min_eq_right h1] at hle; omega
        rw [le_div_iff₀ hM0]
        exact (Nat.le_ceil _).trans (by exact_mod_cast hc)
  have hS : sPass (fun r => (fvqf_sp X M (fvqf_iC M m t) r).1) t ((k : ℝ) / Real.sqrt M) = rs :=
    hgr.csSup_eq
  refine ⟨?_, hS ▸ hgr.1⟩
  rw [hS, fvqf_sp_snd, hidx, hsig]

/-- **The terminal passage index** `ρ` on `Ê_M^ℓ`. -/
lemma fvqf_rho_spec (hX : X ∈ fvf_hatE M l) (hM : 1 ≤ M) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (k : ℕ) :
    fvf_m M t ≤ fvf_rho X M (fvf_m M t) k ∧ fvf_rho X M (fvf_m M t) k < M ∧
      fvf_H X (fvf_rho X M (fvf_m M t) k) ≤ k ∧
      ∀ j, fvf_m M t ≤ j → fvf_H X j ≤ k → fvf_rho X M (fvf_m M t) k ≤ j := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hmM : fvf_m M t < M := by
    unfold fvf_m
    rw [Nat.floor_lt (by positivity)]
    nlinarith
  have hP : fvf_rhoP X M (fvf_m M t) k (M - 1) :=
    Or.inr (Or.inl ⟨by omega, by rw [fvqf_H_pred hX]; exact Nat.zero_le _⟩)
  have hle : fvf_rho X M (fvf_m M t) k ≤ M - 1 := Nat.find_min' _ hP
  have hspec := Nat.find_spec (fvf_rhoP_ex X M (fvf_m M t) k)
  change fvf_rhoP X M (fvf_m M t) k (fvf_rho X M (fvf_m M t) k) at hspec
  have hlt : fvf_rho X M (fvf_m M t) k < M := by omega
  rcases hspec with h | h | h
  · omega
  · refine ⟨h.1, hlt, h.2, fun j hj hH => Nat.find_min' _ (Or.inr (Or.inl ⟨hj, hH⟩))⟩
  · exact absurd (fvqf_burgers_nil hX hlt) h.2

/-- **Terminal passage**: `rPass = max t (ρ/M)` and `⌊rPass · M⌋ = ρ`. -/
lemma fvqf_rPass_eq (hX : X ∈ fvf_hatE M l) (hM : 1 ≤ M) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (k : ℕ) :
    rPass (fun r => (fvqf_sp X M (fvqf_iF M) r).1) t ((k : ℝ) / Real.sqrt M) =
        max t ((fvf_rho X M (fvf_m M t) k : ℝ) / M) ∧
      fvqf_iF M (max t ((fvf_rho X M (fvf_m M t) k : ℝ) / M)) = fvf_rho X M (fvf_m M t) k ∧
      max t ((fvf_rho X M (fvf_m M t) k : ℝ) / M) ∈
        passSetR (fun r => (fvqf_sp X M (fvqf_iF M) r).1) t ((k : ℝ) / Real.sqrt M) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨h1, h2, h3, h4⟩ := fvqf_rho_spec hX hM ht0 ht1 k
  set ρ := fvf_rho X M (fvf_m M t) k with hρ
  have hidx : fvqf_iF M (max t ((ρ : ℝ) / M)) = ρ := by
    unfold fvqf_iF
    rcases le_total t ((ρ : ℝ) / M) with h | h
    · rw [max_eq_right h, div_mul_cancel₀ _ hM0.ne', Nat.floor_natCast]
    · rw [max_eq_left h]
      refine le_antisymm ?_ (Nat.le_floor ((div_le_iff₀ hM0).1 h))
      exact h1
  have hgl : IsLeast (passSetR (fun r => (fvqf_sp X M (fvqf_iF M) r).1) t
      ((k : ℝ) / Real.sqrt M)) (max t ((ρ : ℝ) / M)) := by
    refine ⟨⟨⟨le_max_left _ _, max_le ht1.le ?_⟩, ?_⟩, ?_⟩
    · rw [div_le_one hM0]; exact_mod_cast h2.le
    · simp only [mem_preimage, mem_Iic]
      rw [fvqf_le_iff_H hM, hidx]; exact h3
    · rintro r ⟨⟨htr, hr1⟩, hr⟩
      simp only [mem_preimage, mem_Iic] at hr
      rw [fvqf_le_iff_H hM] at hr
      have hm : fvf_m M t ≤ fvqf_iF M r := Nat.floor_le_floor (by gcongr)
      have := h4 _ hm hr
      refine max_le htr ?_
      rw [div_le_iff₀ hM0]
      exact (by exact_mod_cast this : (ρ : ℝ) ≤ fvqf_iF M r).trans
        (Nat.floor_le (mul_nonneg (ht0.trans htr) hM0.le))
  exact ⟨hgl.csInf_eq, hidx, hgl.1⟩

/-- **Drawdown after `ρ`.** -/
lemma fvqf_drawdown (hX : X ∈ fvf_hatE M l) (hM : 1 ≤ M) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (k : ℕ) {c : ℝ}
    (hdd : ∀ r ∈ Icc (rPass (fun r => (fvqf_sp X M (fvqf_iF M) r).1) t
        ((k : ℝ) / Real.sqrt M)) 1,
      (fvqf_sp X M (fvqf_iF M) (rPass (fun r => (fvqf_sp X M (fvqf_iF M) r).1) t
        ((k : ℝ) / Real.sqrt M))).2 - (fvqf_sp X M (fvqf_iF M) r).2 < c) :
    ∀ j, fvf_rho X M (fvf_m M t) k ≤ j → j ≤ M →
      (fvf_C X (fvf_rho X M (fvf_m M t) k) : ℝ) - fvf_C X j < c * Real.sqrt M := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hsM : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.2 hM0
  obtain ⟨h1, h2, h3, h4⟩ := fvqf_rho_spec hX hM ht0 ht1 k
  obtain ⟨hR, hidx, -⟩ := fvqf_rPass_eq hX hM ht0 ht1 k
  rw [hR] at hdd
  set ρ := fvf_rho X M (fvf_m M t) k with hρ
  intro j hj1 hj2
  set rs := max t ((ρ : ℝ) / M) with hrs
  set r := max rs ((j : ℝ) / M) with hr
  have hr1 : r ≤ 1 := by
    refine max_le (max_le ht1.le ?_) ?_
    · rw [div_le_one hM0]; exact_mod_cast h2.le
    · rw [div_le_one hM0]; exact_mod_cast hj2
  have hidr : fvqf_iF M r = j := by
    rcases le_total rs ((j : ℝ) / M) with h | h
    · rw [hr, max_eq_right h]; unfold fvqf_iF
      rw [div_mul_cancel₀ _ hM0.ne', Nat.floor_natCast]
    · rw [hr, max_eq_left h, hidx]
      have hjρ : j ≤ ρ := by
        rcases le_total t ((ρ : ℝ) / M) with h' | h'
        · rw [hrs, max_eq_right h'] at h
          exact_mod_cast (div_le_div_iff_of_pos_right hM0).1 h
        · rw [hrs, max_eq_left h'] at h
          have := Nat.le_floor ((div_le_iff₀ hM0).1 h)
          change j ≤ fvf_m M t at this
          omega
      omega
  have := hdd r ⟨le_max_left _ _, hr1⟩
  rw [fvqf_sp_snd, fvqf_sp_snd, hidx, hidr, ← sub_div, div_lt_iff₀ hsM] at this
  exact this

/-- `RW` of a shifted word. -/
lemma fvqf_RW_shift (X : Seq) (ρ : ℕ) (b : Burger) (i : ℕ) :
    RW (VC.shiftBy (-(ρ : ℤ)) X) b i = RW X b (ρ + i) - RW X b ρ := by
  induction i with
  | zero => simp [RW_zero]
  | succ i ih =>
    rw [fvqb_RW_succ, ih, show ρ + (i + 1) = (ρ + i) + 1 by ring, fvqb_RW_succ X b (ρ + i),
      VC.Y_shiftBy]
    have : -(((i + 1 : ℕ) : ℤ)) + -(ρ : ℤ) = -(((ρ + i + 1 : ℕ) : ℤ)) := by push_cast; ring
    rw [this]; ring

/-- **Running-maximum identity for the terminal cheeseburger count.** -/
lemma fvqf_cB_terminal (hX : X ∈ fvf_hatE M l) (hNF : ∀ k, Y X k ≠ .flex) {ρ : ℕ}
    (hρ : ρ ≤ M) {a : ℤ} (ha : 0 ≤ a) {Fm : ℝ} (hF : ∀ j ≤ M, (fvf_F X j : ℝ) ≤ Fm) {c : ℝ}
    (hdd : ∀ j, ρ ≤ j → j ≤ M → (fvf_C X ρ : ℝ) - fvf_C X j ≤ c) (hca : c + 2 * (Fm + 1) ≤ a) :
    (cB (window X (-(M : ℤ)) (-(ρ : ℤ) - 1)) .C : ℤ) ≤ a := by
  have hNF' : ∀ k, Y (VC.shiftBy (-(ρ : ℤ)) X) k ≠ .flex := fun k => by
    rw [VC.Y_shiftBy]; exact hNF _
  have hw : window X (-(M : ℤ)) (-(ρ : ℤ) - 1) =
      window (VC.shiftBy (-(ρ : ℤ)) X) (-((M - ρ : ℕ) : ℤ)) (-1) := by
    rw [VC.window_shiftBy]; congr 1 <;> push_cast [Nat.cast_sub hρ] <;> ring
  rw [hw]
  refine cB_le_of_RW hNF' .C (M - ρ) a ha fun i hi => ?_
  rw [fvqf_RW_shift]
  have hb : ∀ j ≤ M, |(RW X .C j : ℝ) + fvf_C X j| ≤ Fm + 1 := by
    intro j hj
    have h1 := fvqf_DT_norm hX hNF hj
    have h2 := norm_snd_le (fvb_D X j + fvqb_T X j)
    simp only [Prod.snd_add, fvb_D, fvqb_T, Real.norm_eq_abs] at h2 h1
    linarith [hF j hj]
  have e1 := abs_le.1 (hb (ρ + i) (by omega))
  have e2 := abs_le.1 (hb ρ hρ)
  have e3 := hdd (ρ + i) (by omega) (by omega)
  have : ((RW X .C (ρ + i) - RW X .C ρ : ℤ) : ℝ) ≤ a := by push_cast; linarith
  exact_mod_cast this

end Passage

end FV
