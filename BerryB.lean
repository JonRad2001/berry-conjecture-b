import BerryB.Quantitative
import BerryB.Success
import BerryB.Contact
import BerryB.ShiftBonus
import BerryB.Payment
import BerryB.Critical
import BerryB.Fractional

/-!
# What remains of Berry's Conjecture B

The proposition Late is H3 of Liuning Peng's comparison in OMA PR 408779
with only the definition name changed. Its necessity is an exchange
calculation. For sufficiency the entire lower region is supplied by
BerryUniform.uniform_two, without using H1 or H2 of that comparison.
-/

namespace BerryUniform

open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (finite_range)
noncomputable section

/-- Credit for this formulation: Liuning Peng, with OpenAI Codex.
The comparison is only at a possible first reversal above the threshold. -/
def Late : Prop :=
  ∀ (k : ℕ) (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d →
    a/(a+b)=c/(c+d) → a+b < c+d → c+d+4 < a+b+((k:ℝ)+1) →
    2 < ((k:ℝ)+1)*(c/(c+d)) →
    pullSecond k a b c d ≤ pullFirst k a b c d →
    pullFirst k a b (c+1) d < pullSecond k a b (c+1) d →
    a*(pullSecond k a b (c+1) d-pullFirst k a b (c+1) d) ≤
      a*(pullFirst k (a+1) b c d-pullSecond k (a+1) b c d) +
      b*max (pullFirst k a (b+1) c d-pullSecond k a (b+1) c d) 0

lemma successor_gap (k : ℕ) (A B : Arm)
    (he : p A = p B) (ih : 0 ≤ G k A B) :
    G (k+1) A B = p A * G k (W A) B + (1-p A) * J k (D A) B -
      p A * F k A (W B) := by
  have hw : 0 ≤ G k (W A) B :=
    ih.trans (G_mono k B (le_add_of_nonneg_right zero_le_one) le_rfl)
  have hd : 0 ≤ G k A (D B) :=
    ih.trans (G_anti k A le_rfl (le_add_of_nonneg_right zero_le_one))
  rw [G_succ,posAvg,negAvg,J_eq _ hw,F_eq _ hd,mul_zero,add_zero,he]

lemma reversal_test (k : ℕ) (A B : Arm)
    (he : p A = p B) (ih : 0 ≤ G k A B) (hw : G k A (W B) < 0) :
    0 ≤ G (k+1) A B ↔
      A.a * (-G k A (W B)) ≤ A.a * G k (W A) B + A.b * J k (D A) B := by
  have hq : (1-p A) * s A = A.b := by
    linarith only [ps A,show s A = A.a + A.b from rfl]
  rw [← mul_le_mul_iff_right₀ (s_pos A),mul_zero,successor_gap k A B he ih,F,
    max_eq_left (neg_nonneg.mpr hw.le)]
  have hid : s A * (p A * G k (W A) B + (1-p A) * J k (D A) B -
      p A * (-G k A (W B))) =
      A.a * G k (W A) B + A.b * J k (D A) B - A.a * (-G k A (W B)) := by
    linear_combination
      (G k (W A) B + G k A (W B)) * (ps A) + J k (D A) B * hq
  rw [hid,sub_nonneg]

lemma late_of_full (proof : ConjectureB) : Late := by
  intro k a b c d ha hb hc hd he ho _ _ prev bad
  let A : Arm := ⟨a,b,ha,hb⟩
  let B : Arm := ⟨c,d,hc,hd⟩
  have step := (reversal_test k A B he (sub_nonneg.mpr prev) (sub_neg.mpr bad)).mp
    (sub_nonneg.mpr (proof (k+1) a b c d ha hb hc hd ho.le he.ge))
  simpa only [A,B,G,J,W,D,neg_sub] using step

lemma equal_of_late (late : Late) (n : ℕ) (A B : Arm) (ho : s A < s B)
    (he : p A = p B) : 0 ≤ G n A B := by
  induction n with
  | zero => rw [G_zero,he,sub_self]
  | succ k ih =>
    rcases le_or_gt (((k:ℝ)+1)*p B) 2 with low|high
    · exact allShort (k+2) (k+1) (by omega) A B ho.le he.ge (by rwa [Nat.cast_succ])
    rcases le_or_gt (s A+((k:ℝ)+1)) (s B+4) with wide|narrow
    · exact sub_nonneg.mpr (finite_range (k+1) _ _ _ _ A.ha A.hb B.ha B.hb
        ho.le he.ge (by rw [Nat.cast_succ]; exact wide))
    rcases le_or_gt 0 (G k A (W B)) with good|bad
    · have hwin : 0 ≤ G k (W A) B :=
        ih.trans (G_mono k B (le_add_of_nonneg_right zero_le_one) le_rfl)
      rw [successor_gap k A B he ih, F_eq _ good, mul_zero, sub_zero]
      exact add_nonneg (mul_nonneg (p_nonneg A) hwin)
        (mul_nonneg (q_nonneg A) (J_nonneg _ _ _))
    apply (reversal_test k A B he ih bad).mpr
    have test := late k _ _ _ _ A.ha A.hb B.ha B.hb he ho narrow high
      (sub_nonneg.mp ih) (sub_neg.mp bad)
    simpa only [G,J,W,D,neg_sub] using test

theorem full_of_late (late : Late) : ConjectureB := by
  intro n a b c d ha hb hc hd ho he
  let A : Arm := ⟨a,b,ha,hb⟩
  let B : Arm := ⟨c,d,hc,hd⟩
  obtain ⟨C,hs,hy,h₁,h₂⟩ := lower_arm (show p B ≤ p A from he)
  apply sub_nonneg.mp
  refine le_trans ?_ (G_mono n B h₁ h₂)
  rcases (hs.le.trans (show s A ≤ s B from ho)).eq_or_lt with h|h
  · have hc' : C.a = B.a := by rw [← ps C,hy,h,ps]
    have hd' : C.b = B.b := by unfold s at h; linarith only [h,hc']
    rw [G_swap]
    exact neg_nonneg.mpr (G_bad n hc'.ge hd'.le)
  exact equal_of_late late n C B h hy

/-- No earlier branch is left to prove. Late itself remains open. -/
theorem full_iff_late : ConjectureB ↔ Late := ⟨late_of_full, full_of_late⟩

end
end BerryUniform
