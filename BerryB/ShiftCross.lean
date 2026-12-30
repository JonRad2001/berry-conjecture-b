import BerryB.ShiftBudget

/-! Two short comparisons after the empirical success fraction
first falls below its reference value. -/
namespace BerryUniform.Shift
noncomputable section

open OMA.R_finance_berry_two_armed_bandit_R3 (avg_le)
variable {A B C : Arm} {m n h : ℕ}

def Apart (A B : Arm) : Prop := 1 ≤ B.a*s A - A.a*s B

lemma Apart.det (u : Apart A B) : 1 ≤ (p B-p A)*s A*s B := by
  rw [show (p B-p A)*s A*s B = p B*s B*s A - p A*s A*s B by ring,ps,ps]
  exact u

lemma Apart.mean (u : Apart A B) : p A < p B := by
  by_contra! h
  have he := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (s_pos A).le) (s_pos B).le
  exact one_pos.not_ge (u.det.trans he)

lemma win_product {x y S T : ℝ} (hx : 0 < x) (h1 : x < 1)
    (hy : x ≤ y) (hs : 0 < S) (ht : 0 < T)
    (u : 1 ≤ (y-x)*S*T) (small : T ≤ S+2) :
    x*((x*S+1)/(S+1)) ≤ y*((y*T+1)/(T+1)) := by
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have he := sub_nonneg.mpr hy
  have hp := hx.trans_le hy
  linarith only [mul_le_mul_of_nonneg_right u (show 0 ≤ x+y by positivity),hy,
    mul_le_mul_of_nonneg_right small (mul_nonneg hx.le (sub_nonneg.mpr h1.le)),
    mul_nonneg he (show 0 ≤ (x+y)*T+S+1 by positivity), sq_nonneg x]

lemma short_one (u : Apart A B) (small : s B ≤ s A+2) : G 1 A B ≤ 0 := by
  have hx := u.mean.le
  have ht : p A*p (W A) ≤ p B*p (W B) := by
    rw [pW,pW,← ps A,← ps B]
    exact win_product (p_pos A) (p_lt A) hx (s_pos A) (s_pos B) u.det small
  have hd : J 0 (D A) B = 0 := by
    rw [J,G_zero,max_eq_right (sub_nonpos.mpr ((pD_lt A).le.trans hx))]
  rw [G_succ,sub_nonpos,posAvg,hd,mul_zero,add_zero]
  refine le_trans ?_ (F_cost _ _ _)
  rw [J,F,G_zero,G_zero,neg_sub,max_eq_left (sub_nonneg.mpr (hx.trans (p_ltW B).le))]
  rcases le_total (p (W A)) (p B) with he|he
  · rw [max_eq_right (sub_nonpos.mpr he),mul_zero]
    exact mul_nonneg (p_nonneg B) (sub_nonneg.mpr (hx.trans (p_ltW B).le))
  rw [max_eq_left (sub_nonneg.mpr he)]
  linarith only [ht]

lemma pos_flip (m : ℕ) (A B : Arm) : negAvg m A B = posAvg m B A := by
  rw [posAvg,negAvg,F_swap,F_swap]

lemma short_two (u : Apart A B) (mass : s A ≤ s B) (small : s B ≤ s A+1) :
    G 2 A B ≤ 0 := by
  have hs := s_pos A
  have ht := s_pos B
  have hp := u.mean.le
  have ha : A.a ≤ B.a := Minimum.shape_le hp mass
  have det := u
  unfold Apart at det
  have hw : p (W A) ≤ p (W B) := by
    rw [pW,pW,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [det,ha,small]
  have hwf : p (D (W A)) ≤ p (D (W B)) := by
    rw [pD,pD,sW,sW,div_le_div_iff₀ (by positivity) (by positivity)]
    change (A.a+1)*_ ≤ (B.a+1)*_
    linarith only [det,ha,small]
  have hww : p (W (W A)) - p (W (W B)) ≤ p B - p A := by
    rw [pW,pW,sW,sW,div_sub_div _ _ (by positivity) (by positivity),
      div_le_iff₀ (by positivity)]
    change (A.a+1+1)*_ - _*(B.a+1+1) ≤ _
    have ed : (p B-p A)*s A*s B ≤ (p B-p A)*((s A+1+1)*(s B+1+1)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (by linarith) ht.le
        (by positivity)) (sub_nonneg.mpr hp)
    linarith only [ed,u.det,det,ha,small]
  have hi : posAvg 0 (W A) B ≤ posAvg 0 (W B) A := by
    refine avg_le (p_nonneg _) (p_lt _).le hw (max_le_max_right _ ?_) (max_le_max_right _ ?_)
      (J_order _ _ _)
    · rw [G_zero,G_zero]
      linarith only [hww]
    · rw [G_zero,G_zero]
      exact sub_le_sub hwf hp
  have hc : negAvg 0 (W B) A = 0 := by
    have e (Z : Arm) (h : p Z ≤ p (W B)) : F 0 (W B) Z = 0 :=
      F_eq _ (by rw [G_zero]; exact sub_nonneg.mpr h)
    rw [negAvg,e _ hw,e _ ((pD_lt A).le.trans (hp.trans (p_ltW B).le)),mul_zero,mul_zero,
      add_zero]
  have hw' : J 1 (W A) B ≤ J 1 (W B) A := by
    apply max_le_max_right
    rw [G_succ,G_succ,hc,sub_zero]
    exact (sub_le_self _ (Contact.cost_nonneg _ _ _)).trans hi
  have hd : J 1 (D A) B = 0 := by
    have hh : 0 ≤ G 1 B (D A) := finite (by rw [sD];exact small)
      ((pD_lt A).le.trans hp) (by rw [sD];norm_num;linarith)
    rw [J,G_swap,max_eq_right (neg_nonpos.mpr hh)]
  rw [G_succ,sub_nonpos,pos_flip]
  exact avg_le (p_nonneg _) (p_lt _).le hp hw' (hd.le.trans (J_nonneg _ _ _)) (J_order _ _ _)

/-- The gap vanishes on the disfavoured side with up to three
units of the shifted index, even with the opposite mass order. -/
lemma crossed (u : Apart A B) (small : h+s B-s A ≤ 3) : G h A B ≤ 0 := by
  rcases le_or_gt (s B) (s A) with mass|mass
  · rw [G_swap]
    exact neg_nonpos.mpr (finite mass u.mean.le (by linarith))
  have hs : (h:ℝ) < 3 := by linarith only [small,mass]
  have ht : h < 3 := by exact_mod_cast hs
  interval_cases h
  · rw [G_zero]; exact sub_nonpos.mpr u.mean.le
  · norm_num at small
    exact short_one u (by linarith)
  · norm_num at small
    exact short_two u mass.le (by linarith)

end
end BerryUniform.Shift
