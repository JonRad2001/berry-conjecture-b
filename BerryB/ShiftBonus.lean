import BerryB.ShiftCoupling

/-!
Sharp sign and quantitative bounds on the shifted range. If a
reference record becomes inactive, restart the induction with the
actual success record, at the same or a shorter shifted horizon.
-/

namespace BerryUniform.Shift
noncomputable section

open OMA.S_finance_berry_two_armed_bandit

variable {X Y A C U : Arm} {n i h : ℕ}

lemma price_down (h : ℕ) (Y : Arm) (ha : A.a ≤ U.a) (hb : U.b ≤ A.b) :
    negAvg h U Y ≤ negAvg h A Y := by
  rw [pos_flip,pos_flip]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (max_le_max_right _ (G_anti _ _ ha hb)) (p_nonneg Y))
    (mul_le_mul_of_nonneg_left (max_le_max_right _ (G_anti _ _ ha hb)) (q_nonneg Y))

/-- If the middle arm already dominates the rival coordinatewise,
an all-success comparison has no restriction on the horizon. -/
lemma between (h : ℕ) (lo : Y.a ≤ C.a) (hi : C.b ≤ Y.b)
    (ha : C.a ≤ U.a) (hb : U.b ≤ C.b) :
    J h C Y + bonus h U C ≤ J h U Y := by
  induction h generalizing U C with
  | zero =>
    have hc := p_coord lo hi
    rw [bonus_zero,J,J,G_zero,G_zero,max_eq_left (sub_nonneg.mpr hc)]
    exact le_trans (by linarith : p C-p Y+(p U-p C) ≤ p U-p Y) (le_max_left _ _)
  | succ h ih =>
    have hw : J h (W C) Y + bonus h (W U) (W C) ≤ J h (W U) Y :=
      ih (lo.trans (le_add_of_nonneg_right zero_le_one)) hi (add_le_add_left ha 1) hb
    have hd : J h (D C) Y ≤ J h (D U) Y :=
      max_le_max_right _ (G_mono h Y ha (add_le_add_left hb 1))
    have step : posAvg h C Y + bonus (h+1) U C ≤ posAvg h U Y := by
      rw [bonus_next]
      exact weighted_step (p_coord ha hb) (p_nonneg U) (p_lt U).le hw hd (J_order _ _ _)
    have hc : 0 ≤ G (h+1) C Y := by
      rw [G_swap]
      exact neg_nonneg.mpr (G_bad _ lo hi)
    refine le_trans ?_ (show G (h+1) U Y ≤ J (h+1) U Y from le_max_left _ _)
    rw [J_eq _ hc,G_succ,G_succ]
    linarith only [step,price_down h Y ha hb]

theorem coordinate (h : ℕ) (ha : Y.a ≤ U.a) (hb : U.b ≤ Y.b) :
    bonus h U Y ≤ G h U Y := by
  have hh : 0 ≤ G h U Y := by rw [G_swap];exact neg_nonneg.mpr (G_bad _ ha hb)
  have he := between (C:=Y) (Y:=Y) h le_rfl le_rfl ha hb
  rw [J_eq h hh] at he
  linarith only [he,J_nonneg h Y Y]

def Lower (n : ℕ) : Prop :=
  ∀ X Y : Arm, s X ≤ s Y → p Y ≤ p X →
    Budget (p Y) (n+s X-s Y) → bonus n X Y ≤ G n X Y

lemma top_le (h : ℕ) (ha : Y.a ≤ C.a) (hb : C.b ≤ Y.b) : top h Y ≤ top h C := by
  have hs := s_pos Y
  have ht := s_pos C
  rw [top,top,div_le_div_iff₀ (by positivity) (by positivity)]
  unfold s

  linarith only [mul_le_mul (add_le_add ha (le_refl (h:ℝ))) hb C.hb.le
    (show 0 ≤ C.a+h by have := C.ha;positivity)]

lemma restart (ih : ∀ m : ℕ, m < n → Lower m) (time : h < n)
    (b : Budget (p Y) (h+s U-s Y)) (cmp : p Y ≤ p U)
    (hb : U.b ≤ Y.b) (lo : Y.a ≤ C.a) (hi : C.b ≤ Y.b) :
    bonus h U C ≤ J h U Y := by
  have bound : bonus h U Y ≤ G h U Y := by
    rcases le_total (s U) (s Y) with hu|hu
    · exact ih h time U Y hu cmp b
    exact coordinate h (Minimum.shape_le cmp hu) hb
  refine le_trans ?_ (bound.trans (show G h U Y ≤ J h U Y from le_max_left _ _))
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (top_le h lo hi) _) (wins_pos h U).le

lemma streak (o : Base X Y) (bud : Budget (p Y) (n+s X-s Y))
    (ih : ∀ m : ℕ, m < n → Lower m)
    (a : Pair X Y A C i i) (hi : 0 < i) (time : h+i ≤ n)
    (hu : s U = s A) (ha : A.a ≤ U.a) (hb : U.b ≤ Y.b) :
    J h C X + bonus h U C ≤ J h U Y := by
  induction h generalizing i A C U with
  | zero =>
    have good : p Y*i ≤ (i:ℝ) := by
      simpa using mul_le_mul_of_nonneg_right (p_lt Y).le (Nat.cast_nonneg (α:=ℝ) i)
    have h' : p X ≤ p C := by
      rw [o.same]
      apply sub_nonneg.mp
      apply nonneg_of_mul_nonneg_left _ (s_pos C)
      rw [(a.lead o).2]
      exact sub_nonneg.mpr good
    rw [bonus_zero,J,J,G_zero,G_zero,max_eq_left (sub_nonneg.mpr h')]
    exact le_trans (by linarith only [o.same] : p C-p X+(p U-p C) ≤ p U-p Y) (le_max_left _ _)
  | succ h ind =>
    have hh : U.b ≤ A.b := by unfold s at hu; linarith only [hu,ha]
    have good : p Y*i ≤ (i:ℝ) := by
      simpa using mul_le_mul_of_nonneg_right (p_lt Y).le (Nat.cast_nonneg (α:=ℝ) i)
    have ht : (h:ℝ)+1+i ≤ n := by exact_mod_cast time
    have cmp : p Y ≤ p U := (a.above o good).trans (p_coord ha hh)
    have hw : J h (W C) X + bonus h (W U) (W C) ≤ J h (W U) Y :=
      ind a.win (by omega) (by omega) (by rw [sW,sW,hu]) (add_le_add_left ha 1) hb
    rcases le_or_gt (G (h+1) C X) 0 with inactive|active
    · have h₁ : Y.a ≤ C.a := by rw [a.right];exact le_add_of_nonneg_right (Nat.cast_nonneg i)
      have h₂ : C.b ≤ Y.b := by
        have h₀ := a.mt
        unfold s at h₀
        linarith only [h₀,a.right]
      rw [J,max_eq_right inactive,zero_add]
      exact restart ih (by omega) (bud.mono le_rfl (by rw [hu,a.ms];push_cast;linarith))
        cmp hb h₁ h₂
    have pay : Fresh n X Y := fresh o (show Earlier n from fun m _ => shifted m) bud
    have exit : Drop n X Y := dropped o bud
    have common : Compare n h X Y := compare o exit pay h
    have hd : J h (D C) X ≤ J h (D U) Y := by
      refine le_trans ?_ (show J h (D A) Y ≤ J h (D U) Y from max_le_max_right _
        (G_mono h Y ha (add_le_add_left hh 1)))
      rcases le_or_gt (p Y*(i+1)) i with kept|gone
      · exact common a.fail (Pair.empty _ _) hi (by omega) le_rfl (by simpa using kept)
          (by simp) (by omega)
      exact exit a (Pair.empty _ _) hi le_rfl le_rfl good gone (by simp) (by omega)
    have left : posAvg h C X + bonus (h+1) U C ≤ posAvg h U Y := by
      rw [bonus_next]
      exact weighted_step ((a.order o good).trans (p_coord ha hh)) (p_nonneg U) (p_lt U).le
        hw hd (J_order _ _ _)
    have right : Minimum.shared h Y U ≤ posAvg h X C := by
      have hh' : 0 ≤ G h U (D Y) := by
        rcases le_total (s U) (s (D Y)) with sm|big
        · exact shifted h U (D Y) sm ((pD_lt Y).le.trans cmp)
            (bud.mono (pD_lt Y).le (by rw [hu,a.ms,sD];linarith only [ht]))
        rw [G_swap]
        exact neg_nonneg.mpr (G_bad h
          (Minimum.shape_le ((pD_lt Y).le.trans cmp) big)
          (hb.trans (le_add_of_nonneg_right zero_le_one)))
      have win := common (Pair.first X Y) a (by omega) le_rfl le_rfl
        (by simpa using (p_lt Y).le) good (by omega)
      have win' : J h (W Y) U ≤ J h (W X) C :=
        le_trans (max_le_max_right _ (G_anti _ _ ha hh)) win
      refine le_trans (min_le_left _ _) ?_
      rw [posAvg,posAvg,o.same,show J h (D Y) U = 0 by rw [← F_swap,F_eq _ hh'],
        mul_zero,add_zero]
      exact (mul_le_mul_of_nonneg_left win' (p_nonneg Y)).trans
        (le_add_of_nonneg_right (mul_nonneg (q_nonneg Y) (J_nonneg _ _ _)))
    rw [Minimum.shared_eq,F_swap,pos_flip] at right
    rw [J_eq _ active.le,G_succ,pos_flip]
    linarith only [left,right]

theorem lower (n : ℕ) : Lower n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U Y ho he hb
    cases n with
    | zero => rw [bonus_zero,G_zero]
    | succ h =>
      obtain ⟨X,hs,hp,ha,hf⟩ := lower_arm he
      have o : Base X Y := ⟨hs.le.trans ho,hp⟩
      have b : Budget (p Y) (↑(h+1:ℕ)+s X-s Y) := by rw [hs];exact hb
      have h₁ : U.b ≤ Y.b := by
        have hh := mul_le_mul (sub_le_sub_left he 1) ho (s_pos U).le (q_nonneg Y)
        linarith only [hh,ps U,ps Y,show s U = U.a+U.b from rfl,show s Y = Y.a+Y.b from rfl]
      have hw : J h (W Y) X + bonus h (W U) (W Y) ≤ J h (W U) Y :=
        streak o b ih (Pair.first X Y) one_pos (by omega)
          (by rw [sW,sW,hs]) (add_le_add_left ha 1) h₁
      have hd : 0 ≤ G h U (D Y) := shifted h U (D Y)
        (by rw [sD]; linarith only [ho]) ((pD_lt Y).le.trans he)
        (hb.mono (pD_lt Y).le (by rw [sD];push_cast;linarith))
      have hh : J h (W Y) U ≤ J h (W Y) X := max_le_max_right _ (G_anti _ _ ha hf)
      rw [G_succ,posAvg,negAvg,F_eq _ hd,F_swap,bonus_next]
      linarith only [mul_le_mul_of_nonneg_left hw (p_nonneg U),
        mul_le_mul he hh (J_nonneg _ _ _) (p_nonneg U),
        mul_nonneg (q_nonneg U) (J_nonneg h (D U) Y)]

theorem gap_lower (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ho : a+b ≤ c+d) (he : c/(c+d) ≤ a/(a+b))
    (hr : n+(a+b)-(c+d) ≤ 2*(⌊1/(c/(c+d))⌋₊:ℝ)+5) :
    wins n ⟨a,b,ha,hb⟩ * ((a+n)/(a+b+n) - (c+n)/(c+d+n)) ≤
      pullFirst n a b c d - pullSecond n a b c d :=
  lower n ⟨a,b,ha,hb⟩ ⟨c,d,hc,hd⟩ ho he
    ((budget_floor (p_pos ⟨c,d,hc,hd⟩)).mpr hr)

/-- Equality occurs precisely for one pull at equal means or identical priors. -/
theorem tie_iff (n : ℕ) (X Y : Arm) (ho : s X ≤ s Y)
    (he : p Y ≤ p X) (hb : n+s X-s Y ≤ 2*(⌊1/p Y⌋₊:ℝ)+5) :
    G n X Y = 0 ↔ p X = p Y ∧ (n = 0 ∨ s X = s Y) := by
  constructor
  · intro h
    have hh := lower n X Y ho he ((budget_floor (p_pos Y)).mpr hb)
    rw [h] at hh
    constructor
    · exact le_antisymm (le_of_not_gt (fun h' =>
        (bonus_strict n X Y ho he (.inl h')).not_ge hh)) he
    · rcases Nat.eq_zero_or_pos n with hz|hz
      · exact .inl hz
      · exact .inr (le_antisymm ho (le_of_not_gt (fun h' =>
          (bonus_strict n X Y ho he (.inr ⟨hz,h'⟩)).not_ge hh)))
  · rintro ⟨hp,h|h⟩
    · rw [h,G_zero,hp,sub_self]
    · have ha : X.a = Y.a := by rw [← ps X,hp,h,ps]
      have hbb : X.b = Y.b := by unfold s at h; linarith only [h,ha]
      unfold G
      rw [ha,hbb,OMA.R_finance_berry_two_armed_bandit_R3.equal_actions,sub_self]

end
end BerryUniform.Shift
