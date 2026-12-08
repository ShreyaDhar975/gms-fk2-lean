import FV.BulkShieldFresh

/-!
# FV §14: the U6 definitions and Lemma `lem:bulk-shield` (the shielding identity)

Source: `source/finite_volume_proof_reviewed.tex` l.4824–4908.

## Definitions (`FV/BulkShieldDefs.lean`)
All for a word `X : Seq` read backwards from `-1`; `fvf_W X j = window X (-j) (-1) = X(-j,-1)`
(`fvf_W X 0 = ∅`, `fvf_W_zero`).
* `fvf_H X j`, `fvf_C X j`, `fvf_F X j`: `cO · .H`, `cO · .C`, `cF ·` of `fvf_W X j`.
* `fvf_J X : ℕ∞`: least `j ≥ 1` with `(fvf_W X j).burgers ≠ []`, and **`⊤` if there is none**.
* `fvf_m N t = ⌊tN⌋₊`, `fvf_k N α = ⌊√(αN)⌋₊`, `fvf_B N b = ⌊b√N/8⌋₊`.
* `fvf_sigma X m k = Nat.findGreatest (H_· ≤ k) m + 1` (`= 1 + max{0 ≤ j ≤ m : H_j ≤ k}`).
* `fvf_rho X N m k : ℕ` = least `j` with `j = N ∨ (m ≤ j ∧ H_j ≤ k) ∨ (1 ≤ j ∧ burger in X(-j,-1))`,
  i.e. `J ∧ N ∧ inf{j ≥ m : H_j ≤ k}` (always `≤ N`). The paper only uses `σ, ρ` on `{J > m}`;
  they are defined everywhere here.
* `fvf_G N t R b α ν`: `m < J`, `(H_m, C_m) ∈ [R⁻¹√N, R√N]²`, `H_j ≥ 2k+2` for
  `⌊(1-t)N⌋ ≤ j ≤ m`, `C_{σ-1} ≤ B/2`, `F_j ≤ N^ν` for `j ≤ m`.
* `fvf_hatE N ℓ` (`Ê_N^ℓ`): `J = N`, `X_{-N} = H`, `X(-N,-1) = ⟨c^ℓ, [H]⟩`.
* `fvf_shield N t b α ν` (`eq:bulk-terminal-shield`): `ρ < J`, `C_ρ ≥ (b/2)√N`, `F_ρ ≤ 2N^ν`,
  `N_C(X(-J,-ρ-1)) ≤ B` (with `J.toNat`; only relevant on `Ê`, where `J = N`).
* `fvf_A N ℓ t R b α ν = fvf_hatE ∩ fvf_G ∩ fvf_shield` (`A_N^ℓ`). The range/parity restriction
  on `ℓ` is not part of the definition (it is not needed for the lemma).

## Main results (this file)
* `fvf_cyl r x = {X | segment X (-r) (-1) = x}`; `fvf_o x = cO (reduce x) .H + cF (reduce x) + 1`
  (`= H_r + F_r + 1` on the cylinder), `fvf_c x = cO (reduce x) .C` (`= C_r`).
* `fvf_ShieldHyp N t R b α ν r X`: `X ∈ G_N ∧ ρ = r ∧ ρ < J ∧ C_r ≥ (b/2)√N ∧ F_r ≤ 2N^ν`.
* **`fvf_bulk_shield`** (Lemma 49, cross-multiplied cylinder form): for `0 < b`, `1 ≤ N`,
  `1/2 ≤ t`, `r < N`, and `∀ X ∈ fvf_cyl r x, fvf_ShieldHyp N t R b α ν r X`,
  `mu p (fvf_A N ℓ t R b α ν ∩ fvf_cyl r x) = mu p (fvf_cyl r x) *
     mu p {X | JH X o = N - r ∧ LH X o = (c : ℤ) - ℓ ∧ NC X (JH X o) ≤ fvf_B N b}`
  with `o = fvf_o x`, `c = fvf_c x` — literally the event of `renewal_cutoff_LLT'` (`m := o`).
  No large-`N` assumption: `C_ρ - C_{σ-1} ≥ b√N/2 - B/2 > B` holds as soon as `b√N > 0`.
* `fvf_bulk_shield_event`: the underlying event identity
  `fvf_A ∩ fvf_cyl r x = fvf_cyl r x ∩ IS.shiftBy (-r) ⁻¹' {…}`.
* **`fvf_A_rho_N`**: `fvf_A N ℓ … ∩ {ρ = N} = ∅` (the case `ρ = N`; only the vanishing of the
  left side is proved: the right side involves `JH`'s junk value `0` at `N - r = 0`).

## Deviations / conventions
* The hypothesis on the history is stated as "every `X` in the cylinder satisfies
  `fvf_ShieldHyp`" (all these conditions are in fact functions of the history, not proved here).
* `1/2 ≤ t` is assumed (the paper has `t ∈ (1/2,1)`); it is used only to get `H_m ≥ 2k+2`. The
  conditions `max F_j ≤ N^ν`, `F_ρ ≤ 2N^ν` and `(H_m, C_m) ∈ …` are not used in the proof.
* `IS.shiftBy (-r) X = X(· - r)` is the fresh word; `IS.mp_shiftBy` gives its law.

Files: `FV/BulkShieldDefs.lean` (definitions, `extractFirst` and monotonicity lemmas),
`FV/BulkShieldDet.lean` (structural lemma `fvf_struct`, two-process lemmas `fvf_inv2_step`,
`fvf_final`), `FV/BulkShieldFresh.lean` (word identity `fvf_fresh_iff`), this file.
-/

open Sheffield Sheffield.Proved MeasureTheory ProbabilityTheory
open GMS.XA GMS.FK2
open scoped Classical

noncomputable section

namespace FV

/-- The cylinder of the history `X_{-r} ⋯ X_{-1} = x`. -/
def fvf_cyl (r : ℕ) (x : List Sym) : Set Seq := {X | Sheffield.segment X (-(r : ℤ)) (-1) = x}

/-- `o = H_ρ + F_ρ + 1`, read off the history. -/
def fvf_o (x : List Sym) : ℕ := cO (reduce x) .H + cF (reduce x) + 1
/-- `c = C_ρ`, read off the history. -/
def fvf_c (x : List Sym) : ℕ := cO (reduce x) .C

/-- The hypotheses of Lemma 49 on a word: `G_N`, `ρ = r`, `ρ < J`, `C_ρ ≥ (b/2)√N`,
`F_ρ ≤ 2N^ν`. -/
def fvf_ShieldHyp (N : ℕ) (t R b α ν : ℝ) (r : ℕ) (X : Seq) : Prop :=
  X ∈ fvf_G N t R b α ν ∧ fvf_rho X N (fvf_m N t) (fvf_k N α) = r ∧ (r : ℕ∞) < fvf_J X ∧
    b / 2 * Real.sqrt N ≤ fvf_C X r ∧ (fvf_F X r : ℝ) ≤ 2 * (N : ℝ) ^ ν

/-- The right-hand event of Lemma 49 (the event of `renewal_cutoff_LLT'` with `m := o`). -/
def fvf_RHS (o : ℕ) (n : ℕ) (d : ℤ) (B : ℕ) : Set Seq :=
  {X | JH X o = n ∧ LH X o = d ∧ NC X (JH X o) ≤ B}

lemma fvf_W_cyl {r : ℕ} {x : List Sym} {X : Seq} (h : X ∈ fvf_cyl r x) :
    fvf_W X r = reduce x := by
  simp only [fvf_cyl, Set.mem_ofPred_eq] at h
  unfold fvf_W window; rw [h]

lemma fvf_W_congr {Y Y' : Seq} {j : ℕ} (h : ∀ i, -(j : ℤ) ≤ i → i ≤ -1 → Y i = Y' i) :
    fvf_W Y j = fvf_W Y' j := by
  unfold fvf_W window; rw [fve_segment_congr h]

lemma fvf_window_shift (X : Seq) {N r : ℕ} (h : r ≤ N) :
    window X (-(N : ℤ)) (-(r : ℤ) - 1) = fvf_W (IS.shiftBy (-(r : ℤ)) X) (N - r) := by
  unfold fvf_W window Sheffield.segment
  rw [show (-(r : ℤ) - 1 - -(N : ℤ) + 1).toNat = N - r by omega,
    show (-1 - -((N - r : ℕ) : ℤ) + 1).toNat = N - r by omega]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [IS.shiftBy]
  congr 1
  omega

/-! ## The structural step -/

lemma fvf_shape {N : ℕ} {t R b α ν : ℝ} {r : ℕ} {X : Seq} (hb : 0 < b) (hN : 1 ≤ N)
    (ht : 1 / 2 ≤ t) (hrN : r < N) (h : fvf_ShieldHyp N t R b α ν r X) :
    ∃ a Q, fvf_B N b < a ∧ fvf_W X r = ⟨List.replicate a (.ord .C) ++ Q, []⟩ := by
  obtain ⟨hG, hρ, hJ, hC, -⟩ := h
  set m := fvf_m N t with hm
  set k := fvf_k N α with hk
  obtain ⟨-, -, -, hmin, hCs, -⟩ := hG
  have hbr := (fvf_J_lt_iff X r).1 hJ
  have hs : fvf_rhoP X N m k r := by rw [← hρ]; exact Nat.find_spec (fvf_rhoP_ex X N m k)
  have hmin' : ∀ j < r, ¬ fvf_rhoP X N m k j := by
    intro j hj; rw [← hρ] at hj; exact Nat.find_min _ hj
  have hbur : ∀ j, j ≤ r → (fvf_W X j).burgers = [] := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [fvf_W_zero]; rfl
    · exact hbr j hj0 hj
  obtain ⟨hmr, hHr⟩ : m ≤ r ∧ fvf_H X r ≤ k := by
    rcases hs with h | h | ⟨-, h⟩
    · omega
    · exact h
    · exact absurd (hbur r le_rfl) h
  have hfl : ⌊(1 - t) * N⌋₊ ≤ m :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg N))
  have hHm := hmin m hfl le_rfl
  set s := Nat.findGreatest (fun j => fvf_H X j ≤ k) m with hsdef
  have hs0 : fvf_H X s ≤ k :=
    Nat.findGreatest_spec (P := fun j => fvf_H X j ≤ k) (Nat.zero_le m)
      (by simp [fvf_H_zero])
  have hsm : s ≤ m := Nat.findGreatest_le m
  have hgt : ∀ j, s < j → j ≤ m → ¬ fvf_H X j ≤ k := fun j h1 h2 =>
    Nat.findGreatest_is_greatest (P := fun j => fvf_H X j ≤ k) h1 h2
  have hsm' : s < m := by
    rcases Nat.lt_or_ge s m with h | h
    · exact h
    · have : s = m := le_antisymm hsm h
      rw [this] at hs0; omega
  have hsr : s + 1 < r := by
    rcases Nat.lt_or_ge (s + 1) r with h | h
    · exact h
    · exact absurd hHr (hgt r (by omega) (by omega))
  have hHmid : ∀ j, s < j → j < r → k < fvf_H X j := by
    intro j h1 h2
    rcases Nat.lt_or_ge m j with h | h
    · by_contra hc
      exact hmin' j h2 (Or.inr (Or.inl ⟨h.le, by omega⟩))
    · exact not_le.1 (hgt j h1 h)
  obtain ⟨P, Q, hord, hP, hQ⟩ := fvf_struct X hsr hbur hs0 hHmid hHr
  have hPr : P = List.replicate P.length (.ord .C) := List.eq_replicate_iff.2 ⟨rfl, hP⟩
  refine ⟨P.length, Q, ?_, ?_⟩
  · -- counting: `C_r ≤ |P| + C_s`
    have hCr : fvf_C X r = P.length + Q.count (.ord .C) := by
      unfold fvf_C cO; rw [hord, List.count_append, hPr, List.count_replicate_self,
        List.length_replicate]
    have hQs : Q.count (.ord .C) ≤ fvf_C X s := hQ.count_le _
    have hσ : fvf_sigma X m k - 1 = s := by simp [fvf_sigma, hsdef]
    rw [hσ] at hCs
    have hsq : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast hN)
    have hy : 0 < b * Real.sqrt N := mul_pos hb hsq
    have hB : (fvf_B N b : ℝ) ≤ b * Real.sqrt N / 8 := Nat.floor_le (by positivity)
    have hCr' : (fvf_C X r : ℝ) ≤ P.length + fvf_C X s := by
      rw [hCr]; push_cast; exact_mod_cast (by omega : P.length + Q.count (.ord .C) ≤
        P.length + fvf_C X s)
    by_contra hcon
    have ha : (P.length : ℝ) ≤ fvf_B N b := by exact_mod_cast not_lt.1 hcon
    nlinarith
  · have e : fvf_W X r = ⟨(fvf_W X r).orders, (fvf_W X r).burgers⟩ := rfl
    rw [e, hord, hbur r le_rfl, ← hPr]

/-! ## The event identity -/

lemma fvf_ShieldHyp_A_iff {N ℓ : ℕ} {t R b α ν : ℝ} {r : ℕ} {X : Seq} (hrN : r < N)
    (h : fvf_ShieldHyp N t R b α ν r X) :
    X ∈ fvf_A N ℓ t R b α ν ↔
      (fvf_J X = N ∧ X (-(N : ℤ)) = .burger .H ∧
        fvf_W X N = ⟨List.replicate ℓ (.ord .C), [.H]⟩ ∧
        cB (fvf_W (IS.shiftBy (-(r : ℤ)) X) (N - r)) .C ≤ fvf_B N b) := by
  obtain ⟨hG, hρ, hJ, hC, hF⟩ := h
  simp only [fvf_A, fvf_hatE, fvf_shield, Set.mem_inter_iff, Set.mem_ofPred_eq, hρ]
  constructor
  · rintro ⟨⟨⟨hJN, hXN, hWN⟩, -⟩, -, -, -, h4⟩
    rw [hJN, ENat.toNat_coe, fvf_window_shift X hrN.le] at h4
    exact ⟨hJN, hXN, hWN, h4⟩
  · rintro ⟨hJN, hXN, hWN, h4⟩
    refine ⟨⟨⟨hJN, hXN, hWN⟩, hG⟩, hJ, hC, hF, ?_⟩
    rw [hJN, ENat.toNat_coe, fvf_window_shift X hrN.le]
    exact h4

/-- **Event identity of Lemma 49.** -/
theorem fvf_bulk_shield_event {N ℓ : ℕ} {t R b α ν : ℝ} {r : ℕ} (x : List Sym)
    (hb : 0 < b) (hN : 1 ≤ N) (ht : 1 / 2 ≤ t) (hrN : r < N)
    (hx : ∀ X ∈ fvf_cyl r x, fvf_ShieldHyp N t R b α ν r X) :
    fvf_A N ℓ t R b α ν ∩ fvf_cyl r x =
      fvf_cyl r x ∩ IS.shiftBy (-(r : ℤ)) ⁻¹'
        fvf_RHS (fvf_o x) (N - r) ((fvf_c x : ℤ) - ℓ) (fvf_B N b) := by
  ext X
  simp only [Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · rintro ⟨hA, hX⟩
    refine ⟨hX, ?_⟩
    obtain ⟨a, Q, hBa, h0⟩ := fvf_shape hb hN ht hrN (hx X hX)
    have hxr : reduce x = ⟨List.replicate a (.ord .C) ++ Q, []⟩ := (fvf_W_cyl hX).symm.trans h0
    have ho : fvf_o x = fvf_hf Q + 1 := by
      simp [fvf_o, hxr, cO, cF, fvf_hf, List.count_append, List.count_replicate]
    have hc : fvf_c x = a + Q.count (.ord .C) := by
      simp [fvf_c, hxr, cO, List.count_append, List.count_replicate]
    rw [ho, hc]
    exact (fvf_fresh_iff X hrN hBa h0 (hx X hX).2.2.1).1
      ((fvf_ShieldHyp_A_iff hrN (hx X hX)).1 hA)
  · rintro ⟨hX, hE⟩
    refine ⟨?_, hX⟩
    obtain ⟨a, Q, hBa, h0⟩ := fvf_shape hb hN ht hrN (hx X hX)
    have hxr : reduce x = ⟨List.replicate a (.ord .C) ++ Q, []⟩ := (fvf_W_cyl hX).symm.trans h0
    have ho : fvf_o x = fvf_hf Q + 1 := by
      simp [fvf_o, hxr, cO, cF, fvf_hf, List.count_append, List.count_replicate]
    have hc : fvf_c x = a + Q.count (.ord .C) := by
      simp [fvf_c, hxr, cO, List.count_append, List.count_replicate]
    rw [ho, hc] at hE
    exact (fvf_ShieldHyp_A_iff hrN (hx X hX)).2
      ((fvf_fresh_iff X hrN hBa h0 (hx X hX).2.2.1).2 hE)

/-! ## Measurability and the probability identity -/

lemma fvf_JH_eq_iff {Y : Seq} {o n : ℕ} (hn : 1 ≤ n) :
    JH Y o = n ↔ NH Y n = o ∧ ∀ j, 1 ≤ j → j < n → NH Y j ≠ o := by
  constructor
  · intro h
    have hex : ∃ j, 1 ≤ j ∧ NH Y j = o := by
      by_contra hne; rw [JH, dif_neg hne] at h; omega
    obtain ⟨-, h2, h3⟩ := JH_spec hex
    rw [h] at h2 h3
    exact ⟨h2, h3⟩
  · rintro ⟨h1, h2⟩
    have hex : ∃ j, 1 ≤ j ∧ NH Y j = o := ⟨n, hn, h1⟩
    obtain ⟨g1, g2, g3⟩ := JH_spec hex
    apply le_antisymm
    · by_contra hlt; exact g3 n hn (by omega) h1
    · by_contra hlt; exact h2 _ g1 (by omega) g2

lemma fvf_RHS_congr {o n B : ℕ} {d : ℤ} (hn : 1 ≤ n) {Y Y' : Seq}
    (h : ∀ i, -(n : ℤ) ≤ i → i ≤ -1 → Y i = Y' i) (hY : Y ∈ fvf_RHS o n d B) :
    Y' ∈ fvf_RHS o n d B := by
  have hW : ∀ j ≤ n, fvf_W Y j = fvf_W Y' j := fun j hj =>
    fvf_W_congr (fun i h1 h2 => h i (by omega) h2)
  obtain ⟨h1, h2, h3⟩ := hY
  obtain ⟨g1, g2⟩ := (fvf_JH_eq_iff hn).1 h1
  have e1 : JH Y' o = n := by
    refine (fvf_JH_eq_iff hn).2 ⟨?_, fun j hj1 hj2 => ?_⟩
    · rw [fvf_NH_eq, ← hW n le_rfl]; exact g1
    · rw [fvf_NH_eq, ← hW j hj2.le]; exact g2 j hj1 hj2
  refine ⟨e1, ?_, ?_⟩
  · change ((cB (fvf_W Y' (JH Y' o)) .C : ℕ) : ℤ) - (cO (fvf_W Y' (JH Y' o)) .C : ℕ) = d
    change ((cB (fvf_W Y (JH Y o)) .C : ℕ) : ℤ) - (cO (fvf_W Y (JH Y o)) .C : ℕ) = d at h2
    rw [h1] at h2
    rw [e1, ← hW n le_rfl]; exact h2
  · rw [h1] at h3
    rw [e1, fvf_NC_eq, ← hW n le_rfl]; exact h3

lemma fvf_RHS_dep {o n B : ℕ} {d : ℤ} (hn : 1 ≤ n) :
    IS.DepOn (Finset.Icc (-(n : ℤ)) (-1)) (fvf_RHS o n d B) := by
  intro Y Y' h
  have h' : ∀ i, -(n : ℤ) ≤ i → i ≤ -1 → Y i = Y' i := fun i h1 h2 =>
    h i (Finset.mem_Icc.2 ⟨h1, h2⟩)
  exact ⟨fvf_RHS_congr hn h', fvf_RHS_congr hn (fun i h1 h2 => (h' i h1 h2).symm)⟩

/-- **Lemma 49 (`lem:bulk-shield`)**, cross-multiplied cylinder form. -/
theorem fvf_bulk_shield (p : unitInterval) {N ℓ : ℕ} {t R b α ν : ℝ} {r : ℕ} (x : List Sym)
    (hb : 0 < b) (hN : 1 ≤ N) (ht : 1 / 2 ≤ t) (hrN : r < N)
    (hx : ∀ X ∈ fvf_cyl r x, fvf_ShieldHyp N t R b α ν r X) :
    mu p (fvf_A N ℓ t R b α ν ∩ fvf_cyl r x) =
      mu p (fvf_cyl r x) *
        mu p {X | JH X (fvf_o x) = N - r ∧ LH X (fvf_o x) = (fvf_c x : ℤ) - ℓ ∧
          NC X (JH X (fvf_o x)) ≤ fvf_B N b} := by
  rw [fvf_bulk_shield_event x hb hN ht hrN hx]
  have hn : 1 ≤ N - r := by omega
  have hE := fvf_RHS_dep (o := fvf_o x) (d := (fvf_c x : ℤ) - ℓ) (B := fvf_B N b) hn
  have hcyl : IS.DepOn (Finset.Icc (-(r : ℤ)) (-1)) (fvf_cyl r x) := by
    intro X X' h
    simp only [fvf_cyl, Set.mem_ofPred_eq]
    rw [fve_segment_congr (fun i h1 h2 => h i (Finset.mem_Icc.2 ⟨h1, h2⟩))]
  have hpre : IS.DepOn (Finset.Icc (-(N : ℤ)) (-(r : ℤ) - 1))
      (IS.shiftBy (-(r : ℤ)) ⁻¹' fvf_RHS (fvf_o x) (N - r) ((fvf_c x : ℤ) - ℓ) (fvf_B N b)) := by
    intro X X' h
    simp only [Set.mem_preimage]
    apply hE
    intro i hi
    simp only [Finset.mem_Icc] at hi
    simp only [IS.shiftBy]
    exact h _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  have hdisj : Disjoint (Finset.Icc (-(r : ℤ)) (-1)) (Finset.Icc (-(N : ℤ)) (-(r : ℤ) - 1)) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_Icc] at h1 h2
    omega
  rw [IS.indep_inter p hdisj hcyl hpre,
    (IS.mp_shiftBy p (-(r : ℤ))).measure_preimage hE.measurableSet.nullMeasurableSet]
  rfl

/-- **The case `ρ = N`.** `A_N^ℓ` does not meet `{ρ = N}` (Ê forces `J = N`, the shield
forces `ρ < J`). -/
theorem fvf_A_rho_N (N ℓ : ℕ) (t R b α ν : ℝ) :
    fvf_A N ℓ t R b α ν ∩ {X | fvf_rho X N (fvf_m N t) (fvf_k N α) = N} = ∅ := by
  ext X
  simp only [fvf_A, fvf_hatE, fvf_shield, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨⟨⟨hJ, -, -⟩, -⟩, h1, -⟩, h2⟩
  rw [h2, hJ] at h1
  exact lt_irrefl _ h1

/-- Cylinder form of the case `ρ = N`. -/
theorem fvf_bulk_shield_rhoN (N ℓ : ℕ) (t R b α ν : ℝ) (x : List Sym)
    (hx : ∀ X ∈ fvf_cyl N x, fvf_rho X N (fvf_m N t) (fvf_k N α) = N) :
    fvf_A N ℓ t R b α ν ∩ fvf_cyl N x = ∅ := by
  apply Set.eq_empty_of_subset_empty
  intro X ⟨hA, hX⟩
  rw [← fvf_A_rho_N N ℓ t R b α ν]
  exact ⟨hA, hx X hX⟩

end FV
