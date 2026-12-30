import BerryB.ShiftBonus
import BerryB.Contact

/-!
The remaining condition compares only the two success updates.
Neither the condition nor its converse assumes the conjecture at
other horizons. Shorter instances are used inside strong induction.
-/
namespace BerryUniform

open OMA.S_finance_berry_two_armed_bandit

noncomputable section

variable {A B : Arm} {m n : ℕ}

theorem bonus_nonneg (n : ℕ) (X Y : Arm) (ho : s X ≤ s Y) (he : p Y ≤ p X) :
    0 ≤ bonus n X Y := by
  have hx := s_pos X
  have hy := s_pos Y
  have hq := q_pos Y
  have hm := sub_nonneg.mpr he
  have hd := sub_nonneg.mpr ho
  have hw := wins_pos n X
  rw [bonus, top_diff]
  positivity

namespace Contact

lemma free (ng : 0 ≤ G n (W A) (W B)) : 0 ≤ L n (W A) B := by
  have hs := s_pos A
  have ng' := ng.trans (G_anti n (W A) (B:=D B) (le_add_of_nonneg_right zero_le_one)
    (le_add_of_nonneg_right zero_le_one))
  have zero : negAvg n (W A) B = 0 := by
    rw [negAvg,F_eq n ng,F_eq n ng',mul_zero,mul_zero,add_zero]
  have hw : G (n+1) (W A) B ≤ J (n+1) (W A) B := le_max_left _ _
  rw [G_succ,posAvg,pW] at hw
  have hz : (A.a+1)*J n (W (W A)) B + (s A - A.a)*J n (D (W A)) B -
      (s A +1)*negAvg n (W A) B ≤ (s A+1)*J (n+1) (W A) B := by
    have hm := mul_le_mul_of_nonneg_left hw (show 0 ≤ s A+1 by positivity)
    have he : (s A+1)*((A.a+1)/(s A+1)) = A.a+1 := by field_simp
    linarith only [hm,congrArg (· * J n (W (W A)) B) he,congrArg (· * J n (D (W A)) B) he]
  rw [L,sW]
  rw [zero] at hz
  have hq := adjacent_zero n (W A) B
  change (A.a+1+1)*J n (D (W A)) B ≤ (A.a+1)*J n (W (W A)) B at hq
  linarith only [hz,hq]

/-- At the ordered parent a strict reversal forces the failure child
to be strictly negative. -/
theorem parent (small : Below n) (ha : A.a ≤ B.a)
    (bothWin : 0 ≤ G n (W A) (W B)) (prev : 0 ≤ G (n+1) A B) :
    s A * F (n+2) A B ≤ (s A+2)*F (n+1) (D A) B := by
  have h := good small
  have hd : 0 ≤ G (n+1) A (D B) :=
    prev.trans (G_anti _ A le_rfl (le_add_of_nonneg_right zero_le_one))
  exact sub_nonpos.mp (combine (h.upper (add_le_add_left ha 1)) (upper_inactive hd)
    (free bothWin) (h.lower ha)).2

end Contact

/-- Only one comparison, outside the shifted range. All the displayed
state checks are for this same pair and its posterior updates. -/
def Critical : Prop :=
  ∀ (m : ℕ) (A B : Arm), s A < s B → p A = p B →
    2*(⌊1/p B⌋₊:ℝ)+5 < (m:ℝ)+2+s A-s B →
    0 ≤ G (m+1) A B → 0 ≤ G m (W A) (W B) →
    G (m+1) (D A) B < 0 → G (m+1) A (W B) < 0 →
    G (m+1) (W B) A ≤ G (m+1) (W A) B

lemma critical_step (he : p A = p B) (prev : 0 ≤ G n A B)
    (hd : G n (D A) B < 0) (hw : G n A (W B) < 0) :
    0 ≤ G (n+1) A B ↔ G n (W B) A ≤ G n (W A) B := by
  have win := prev.trans (G_mono n B (C:=W A) (le_add_of_nonneg_right zero_le_one) le_rfl)
  have lose := prev.trans (G_anti n A (B:=D B) le_rfl (le_add_of_nonneg_right zero_le_one))
  have bad : 0 ≤ G n (W B) A := by rw [G_swap];exact neg_nonneg.mpr hw.le
  rw [G_succ,posAvg,negAvg,J_eq _ win,show J n (D A) B = 0 from max_eq_right hd.le,
    F_eq _ lose,F_swap,J_eq _ bad,he,mul_zero,add_zero,add_zero,sub_nonneg,
    mul_le_mul_iff_right₀ (p_pos B)]

lemma win_mean (ho : s A ≤ s B) (he : p A = p B) : p (W B) ≤ p (W A) := by
  have ha := s_pos A
  have hb := s_pos B
  rw [pW,pW,div_le_div_iff₀ (by positivity) (by positivity),← ps A,← ps B,he]
  linarith only [mul_nonneg (q_nonneg B) (sub_nonneg.mpr ho)]

lemma critical_equal (test : Critical) (small : Contact.Below n)
    (ho : s A < s B) (he : p A = p B) : 0 ≤ G n A B := by
  rcases le_or_gt ((n:ℝ)+s A-s B) (2*(⌊1/p B⌋₊:ℝ)+5) with low|high
  · exact Shift.extended A B ho.le he.ge low
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, n = m+2 := by
    have ng : 2 ≤ n := by
      have hh := Nat.cast_nonneg (α:=ℝ) ⌊1/p B⌋₊
      by_contra! h
      have hv : (n:ℝ) ≤ 1 := by exact_mod_cast (show n ≤ 1 by omega)
      linarith
    exact ⟨n-2, by omega⟩
  push_cast at high
  have prev := small (m+1) (by omega) A B ho.le he.ge
  have bothWin := small m (by omega) (W A) (W B) (by rw [sW,sW];linarith only [ho])
    (win_mean ho.le he)
  have ha := Minimum.shape_le he.le ho.le
  by_contra! bad
  have hd : G (m+1) (D A) B < 0 := by
    by_contra! h
    have bound := Contact.parent (small.cut (by omega)) ha bothWin prev
    rw [F_eq _ h,mul_zero,F,max_eq_left (neg_nonneg.mpr bad.le)] at bound
    exact (mul_pos (s_pos A) (neg_pos.mpr bad)).not_ge bound
  have hw : G (m+1) A (W B) < 0 := by
    by_contra! h
    have lose := prev.trans (G_anti (m+1) A (B:=D B) le_rfl (le_add_of_nonneg_right zero_le_one))
    rw [G_succ,negAvg,F_eq _ h,F_eq _ lose,mul_zero,mul_zero,add_zero,sub_zero] at bad
    exact bad.not_ge (Contact.pos_nonneg _ _ _)
  exact bad.not_ge ((critical_step he prev hd hw).mpr (test m A B ho he high prev bothWin hd hw))

theorem full_of_critical (test : Critical) : ConjectureB := by
  have all (n : ℕ) (A B : Arm) (ho : s A ≤ s B) (he : p B ≤ p A) : 0 ≤ G n A B := by
    induction n using Nat.strong_induction_on generalizing A B with
    | h n ih =>
      obtain ⟨U,hs,hu,ha,hb⟩ := lower_arm he
      refine le_trans ?_ (G_mono n B ha hb)
      rcases (hs.le.trans ho).eq_or_lt with same|less
      · rw [Minimum.same hu same]
        linarith only [G_swap n B B]
      exact critical_equal test ih less hu
  intro n a b c d ha hb hc hd ho he
  exact sub_nonneg.mp (all n ⟨a,b,ha,hb⟩ ⟨c,d,hc,hd⟩ ho he)

theorem full_iff_critical : ConjectureB ↔ Critical := by
  refine ⟨?_,full_of_critical⟩
  intro full m A B ho he _ prev _ hd hw
  exact (critical_step he prev hd hw).mp (sub_nonneg.mpr
    (full (m+2) _ _ _ _ A.ha A.hb B.ha B.hb ho.le he.ge))

end
end BerryUniform
