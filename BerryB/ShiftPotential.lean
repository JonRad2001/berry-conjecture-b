import BerryB.ContactRatio

/-!
The one-arm potential after a failure, with no bound on the success
shape. This version is used only along histories that stay within
the current induction range.
-/

namespace BerryUniform.Shift
noncomputable section

open OMA.R_finance_berry_two_armed_bandit_R3 (avg_le)
variable {A B C : Arm} {m n : ℕ}

def Reserve (m : ℕ) (A B : Arm) : Prop :=
  negAvg m A B ≤ p A * G m (W A) B + (1+p A)*F m (D A) B

lemma Reserve.gain' (h : Reserve m A B) : gain m A B := by
  rcases le_or_gt (G m (D A) B) 0 with g|g
  · exact gain_weak g
  unfold Reserve at h
  rw [F_eq m g.le,mul_zero,add_zero] at h
  unfold gain
  refine le_trans ?_ (show G (m+1) A B ≤ J (m+1) A B from le_max_left _ _)
  rw [G_succ,posAvg]
  linarith only [h,mul_le_mul_of_nonneg_left
    (show G m (W A) B ≤ J m (W A) B from le_max_left _ _) (p_nonneg A)]

lemma Reserve.cost (h : Reserve m A B) :
    F (m+1) A B ≤ (1+p A)*F m (D A) B - p A * F m (W A) B := by
  unfold Reserve at h
  rw [F,F_J m (W A),G_succ,posAvg]
  refine max_le ?_ ?_
  · linarith only [h,mul_nonneg (q_nonneg A) (J_nonneg m (D A) B)]
  · rw [← F_J]
    linarith only [mul_le_mul_of_nonneg_left (F_order m A B) (p_nonneg A),
      F_nonneg m (D A) B]

/-- Every outcome satisfies the same bound at the bottom of the tree.
The mass and the success count need not be integers. -/
lemma floor_mean (ha : A.a ≤ B.a) (hq : p (D A) ≤ p B) :
    2*p (D A) - p A ≤ p (D B) := by
  have hs := s_pos A
  have ht := s_pos B
  rcases le_total (s B) (s A) with ht'|ht'
  · have h : p (D A) ≤ p (D B) := by
      rw [pD,pD]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact mul_le_mul ha (add_le_add_left ht' 1) (by positivity) B.ha.le
    linarith only [h,pD_lt A]
  have h : p (D A)*s A / (s A+1) ≤ p (D B) := by
    rw [pD B,div_le_div_iff₀ (by positivity) (by positivity),← ps B]
    linarith only [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hq ht.le) (show 0 ≤ s A+1 by positivity),
      mul_le_mul_of_nonneg_left ht' (p_nonneg (D A))]
  have e : p (D A)*(s A+1) = p A*s A := by rw [← sD,ps,ps]; rfl
  refine le_trans ?_ h
  rw [le_div_iff₀ (by positivity)]
  linarith only [e,pD_lt A]

lemma initial (ha : A.a ≤ B.a) (hq : p (D A) ≤ p B) :
    Reserve 0 A B := by
  have hh (C : Arm) (hm : p (D B) ≤ p C) :
      F 0 A C ≤ p C + p A - 2*p (D A) := by
    rw [F,G_zero]
    exact max_le (by linarith only [pD_lt A]) (by linarith only [floor_mean ha hq,hm])
  have hg : negAvg 0 A B ≤ p B + p A - 2*p (D A) := by
    rw [negAvg]
    linarith only [p_avg B,
      mul_le_mul_of_nonneg_left (hh (W B) ((pD_lt B).le.trans (p_ltW B).le)) (p_nonneg B),
      mul_le_mul_of_nonneg_left (hh (D B) le_rfl) (q_nonneg B)]
  rw [Reserve,F,G_zero,G_zero,neg_sub,max_eq_left (sub_nonneg.mpr hq)]
  linarith only [hg,p_avg A]

lemma step (hd : Reserve m (D A) B) (hw : Reserve m A (W B))
    (hf : Reserve m A (D B))
    (hq : 2*J m (D (W A)) B ≤ J m (W (W A)) B) :
    Reserve (m+1) A B := by
  have hc : negAvg (m+1) A B ≤
      (1+p A)*negAvg m (D A) B - p A * negAvg m (W A) B := by
    unfold negAvg
    linarith only [mul_le_mul_of_nonneg_left hw.cost (p_nonneg B),
      mul_le_mul_of_nonneg_left hf.cost (q_nonneg B)]
  have he : ((1+p A)*p (D A) - p A*(1-p (W A)))*J m (D (W A)) B ≤
      p A * p (W A)*J m (W (W A)) B := by
    have hh := mul_le_mul_of_nonneg_left hq (mul_nonneg (p_nonneg A) (p_nonneg (W A)))
    linarith only [hh,congrArg (· * J m (D (W A)) B) (p_avg A),
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((pD_lt A).le.trans (p_ltW A).le) (p_nonneg A))
          (J_nonneg m (D (W A)) B)]
  have hi := hd.gain'
  unfold gain at hi
  rw [Reserve,F_succ,G_succ,posAvg,posAvg,show W (D A) = D (W A) by rfl]
  linarith only [hc,he,mul_le_mul_of_nonneg_left hi (add_nonneg zero_le_one (p_nonneg A))]

lemma price_mono (m : ℕ) (A : Arm) (ha : B.a ≤ C.a) (hb : C.b ≤ B.b) :
    negAvg m A B ≤ negAvg m A C := by
  apply avg_le (p_nonneg B) (p_lt B).le (p_coord ha hb)
  · exact max_le_max_right _ (neg_le_neg (G_anti m A (B:=W B) (C:=W C)
      (add_le_add_left ha 1) hb))
  · exact max_le_max_right _ (neg_le_neg (G_anti m A (B:=D B) (C:=D C)
      ha (add_le_add_left hb 1)))
  · exact max_le_max_right _ (neg_le_neg (G_anti m A (B:=D C) (C:=W C)
      (le_add_of_nonneg_right zero_le_one) (le_add_of_nonneg_right zero_le_one)))

/-- Moving B up to the boundary only needs a nonnegative gap at the
boundary itself. No additional monotonicity of the reserve is needed. -/
lemma move (ha : B.a ≤ C.a) (hb : C.b ≤ B.b)
    (hh : 0 ≤ G m (D A) C) (h : Reserve m A C) : Reserve m A B := by
  rw [Reserve,F_eq m hh,mul_zero,add_zero] at h
  exact ((price_mono m A ha hb).trans (h.trans
    (mul_le_mul_of_nonneg_left (G_anti _ _ ha hb) (p_nonneg A)))).trans
      (le_add_of_nonneg_right (mul_nonneg (add_nonneg zero_le_one (p_nonneg A))
        (F_nonneg m (D A) B)))

lemma raise_arm (h : p B ≤ p A) :
    ∃ C : Arm, s C = s B ∧ p C = p A ∧ B.a ≤ C.a ∧ C.b ≤ B.b := by
  let C : Arm := ⟨p A*s B,(1-p A)*s B,
    mul_pos (p_pos A) (s_pos B),mul_pos (q_pos A) (s_pos B)⟩
  have hs : s C = s B := by
    change p A*s B+(1-p A)*s B = s B
    ring
  have he : p C = p A := by
    unfold p at ⊢
    rw [hs]
    exact mul_div_cancel_right₀ (p A) (s_pos B).ne'
  have ha : B.a ≤ C.a := by rw [← ps B]; exact mul_le_mul_of_nonneg_right h (s_pos B).le
  refine ⟨C,hs,he,ha,?_⟩
  unfold s at hs
  linarith only [hs,ha]

end
end BerryUniform.Shift
