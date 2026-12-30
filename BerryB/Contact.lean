import BerryB.Integral
import BerryB.ContactRatio

/-!
Comparison after one observed failure. Only shorter instances are used.
The proof is conditional on Below n and leaves Conjecture B open.
The argument was developed for Jonathan Radeck with OpenAI Codex.
-/

namespace BerryUniform.Contact
noncomputable section

variable {A B : Arm} {n N : ℕ}

def L (n : ℕ) (A B : Arm) : ℝ :=
  s A * J (n+1) A B - (s A+1) * J n (D A) B

def H (n : ℕ) (A B : Arm) : ℝ :=
  s A * F (n+1) A B - (s A+2) * F n (D A) B

structure Good (n : ℕ) : Prop where
  lower : ∀ {A B : Arm}, A.a ≤ B.a → 0 ≤ L n A B
  upper : ∀ {A B : Arm}, A.a+1 ≤ B.a → H n A B ≤ 0

lemma lower_inactive (h : J n (D A) B = 0) : 0 ≤ L n A B := by
  rw [L,h,mul_zero,sub_zero]
  exact mul_nonneg (s_pos A).le (J_nonneg _ _ _)

lemma upper_inactive (h : 0 ≤ G (n+1) A B) : H n A B ≤ 0 := by
  have := s_pos A
  rw [H,F_eq _ h,mul_zero]
  exact sub_nonpos.mpr (mul_nonneg (by positivity) (F_nonneg _ _ _))

lemma gap_pos (h : 0 < J n A B) : 0 < G n A B := by
  by_contra! h'
  rw [J,max_eq_right h'] at h
  exact lt_irrefl _ h

lemma both (h : H n A B ≤ L n A B) : 0 ≤ L n A B ∧ H n A B ≤ 0 := by
  have hs := s_pos A
  constructor
  · rcases (J_nonneg n (D A) B).eq_or_lt with h'|h'
    · exact lower_inactive h'.symm
    · refine le_trans ?_ h
      rw [H,F_eq _ (gap_pos h').le,mul_zero,sub_zero]
      exact mul_nonneg hs.le (F_nonneg _ _ _)
  · rcases le_or_gt 0 (G (n+1) A B) with hg|hg
    · exact upper_inactive hg
    · refine h.trans ?_
      rw [L,J,max_eq_right hg.le,mul_zero]
      exact sub_nonpos.mpr (mul_nonneg (by positivity) (J_nonneg _ _ _))

lemma drop_order (ha : A.a ≤ B.a) (hh : 0 < J n (D A) B) :
    A.b+1 < B.b := by
  by_contra! h
  exact (gap_pos hh).not_ge (G_bad n ha h)

lemma after_win (ha : A.a ≤ B.a) (hh : 0 < J n (D A) B) :
    s A+1 < s B := by
  unfold s
  linarith only [drop_order ha hh,ha]

lemma zero_upper (ha : A.a+1 ≤ B.a) : H 0 A B ≤ 0 := by
  have hs := s_pos A
  have h : G 0 (D A) B ≤ G 1 A B := by
    rcases le_or_gt (s A) (s B) with hmass|hmass
    · exact (Integral.one hmass).le
    · have h₁ : G 0 A (D B) ≤ 0 := G_bad _ (le_trans
        (le_add_of_nonneg_right zero_le_one) ha) (by
          change B.b + 1 ≤ A.b
          unfold s at hmass
          linarith only [ha,hmass])
      have h₂ : G 0 A (W B) ≤ 0 :=
        (G_anti _ A (le_add_of_nonneg_right zero_le_one)
          (le_add_of_nonneg_right zero_le_one)).trans h₁
      have hh : negAvg 0 A B = p B - p A := by
        rw [negAvg,F,F,max_eq_left (neg_nonneg.mpr h₂),max_eq_left (neg_nonneg.mpr h₁),
          G_zero,G_zero]
        linarith only [p_avg B]
      rw [G_succ,hh,G_zero]
      linarith only [pos_nonneg 0 A B,pD_lt A]
  have hf : F 1 A B ≤ F 0 (D A) B := max_le_max_right _ (neg_le_neg h)
  rw [H]
  linarith only [mul_le_mul_of_nonneg_left hf hs.le, F_nonneg 0 (D A) B]

lemma zero_lower (ha : A.a ≤ B.a) : 0 ≤ L 0 A B := by
  rcases (J_nonneg 0 (D A) B).eq_or_lt with he|he
  · exact lower_inactive he.symm
  have hs := s_pos A
  have hv := s_pos B
  have ho := after_win ha he
  have ht := gap_pos he
  have hu : p B < p A := by
    rw [G_zero] at ht
    exact (sub_pos.mp ht).trans (pD_lt A)
  have hc : F 0 A (D B) = 0 := by
    apply F_eq
    rw [G_zero]
    exact sub_nonneg.mpr ((pD_lt B).le.trans hu.le)
  have hx : s A * F 0 A (W B) ≤ 1 := by
    rw [mul_comm,← le_div_iff₀ hs,F,G_zero,neg_sub]
    refine max_le ?_ (by positivity)
    have hw : p (W B)-p B ≤ 1 / (s B+1) := by
      rw [pW,sub_le_iff_le_add, ← sub_le_iff_le_add', ← sub_div, div_le_iff₀ (by positivity)]
      linarith only [ps B,p_nonneg B]
    exact (sub_le_sub_left hu.le _).trans (hw.trans
      (one_div_le_one_div_of_le hs (by linarith only [ho])))
  have hd : (s A+1) * p (D A) = A.a := by rw [mul_comm,← sD]; exact ps (D A)
  have hp : p A - p B ≤ posAvg 0 A B := by
    have hh (X : Arm) : p X - p B ≤ J 0 X B := by rw [J,G_zero]; exact le_max_left _ _
    unfold posAvg
    linarith only [p_avg A,mul_le_mul_of_nonneg_left (hh (W A)) (p_nonneg A),
      mul_le_mul_of_nonneg_left (hh (D A)) (q_nonneg A)]
  have hg : G 1 A B ≤ J 1 A B := le_max_left _ _
  rw [G_succ,negAvg,hc] at hg
  rw [L,J_eq _ ht.le,G_zero]
  linarith only [hd,ps A,mul_le_mul_of_nonneg_left hx (p_nonneg B),
    mul_le_mul_of_nonneg_left hp hs.le,mul_le_mul_of_nonneg_left hg hs.le]

lemma initial : Good 0 := ⟨fun h => zero_lower h,fun h => zero_upper h⟩

lemma identity (n : ℕ) (A B : Arm) :
    H (n+1) A B - L (n+1) A B =
      p B * H n A (W B) + (1-p B) * H n A (D B) -
      p (D A) * L n (W A) B - (1-p (D A)) * L n (D A) B := by
  have hpx : s A * p A = (s A+1)*p (D A) := by
    rw [mul_comm,ps,mul_comm,← sD]
    exact (ps (D A)).symm
  have hxt : W (D A) = D (W A) := rfl
  unfold H L
  rw [F_J (n+2),F_J (n+1) (D A) B,G_succ (n+1),G_succ n (D A),
    sW,sD,posAvg,posAvg,negAvg,negAvg,hxt]
  linarith only [congrArg (· * J (n+1) (W A) B) hpx,
    congrArg (· * J (n+1) (D A) B) hpx]

lemma lower_win (sh : Below (n+1)) (h : Good n)
    (ha : A.a ≤ B.a) (hc : B.a < A.a+1)
    (hh : 0 < J (n+1) (D A) B) : 0 ≤ L n (W A) B := by
  have hs := s_pos A
  have ho := after_win ha hh
  have hw : G (n+1) (W A) B ≤ J (n+1) (W A) B := le_max_left _ _
  rw [G_succ,posAvg,pW] at hw
  have hz : (A.a+1)*J n (W (W A)) B + (s A - A.a)*J n (D (W A)) B -
      (s A +1)*negAvg n (W A) B ≤ (s A+1)*J (n+1) (W A) B := by
    have hm := mul_le_mul_of_nonneg_left hw (show 0 ≤ s A+1 by positivity)
    have he : (s A+1)*((A.a+1)/(s A+1)) = A.a+1 := by field_simp
    linarith only [hm,congrArg (· * J n (W (W A)) B) he,congrArg (· * J n (D (W A)) B) he]
  rw [L,sW]
  rcases (cost_nonneg n (W A) B).eq_or_lt with he|he
  · rw [← he] at hz
    have hq := adjacent_zero n (W A) B
    change (A.a+1+1)*J n (D (W A)) B ≤ (A.a+1)*J n (W (W A)) B at hq
    linarith only [hz,hq]
  · have hf : G n (W A) (W B) < 0 := by
      by_contra! h'
      have h'' : 0 ≤ G n (W A) (D B) := h'.trans
        (G_anti n _ (le_add_of_nonneg_right zero_le_one) (le_add_of_nonneg_right zero_le_one))
      rw [negAvg,F_eq n h',F_eq n h'',mul_zero,mul_zero,add_zero] at he
      exact lt_irrefl _ he
    have hp : p (W A) < p (W B) := by
      by_contra! h'
      exact hf.not_ge (sh n (by omega) _ _ (by rw [sW,sW];linarith only [ho]) h')
    have hμ : p (D A) ≤ p B := by
      by_contra! h'
      have hg := h'.trans (pD_lt A)
      have h₁ := s_pos B
      rw [pW,pW,div_lt_div_iff₀ (by positivity) (by positivity)] at hp
      have h₂ : B.a * s A < A.a * s B :=
        (div_lt_div_iff₀ h₁ hs).mp hg
      have hab := drop_order ha hh
      unfold s at hp h₂
      linarith only [hp,h₂,hab]
    have hR := double sh hc.le hμ
    have hb := h.lower (A:=D A) (B:=B) ha
    rw [L,sD] at hb
    have hf' := gap_pos hh
    rw [J_eq _ hf'.le,G_succ,posAvg,pD] at hb
    have hxt : W (D A) = D (W A) := rfl
    rw [hxt] at hb
    have hm : (s A+1)*(A.a/(s A+1)) = A.a := by field_simp
    linarith only [hz,mul_le_mul_of_nonneg_left hR (show 0 ≤ A.a+1 by have := A.ha; positivity),
      hb,congrArg (· * J n (D (W A)) B) hm,congrArg (· * J n (D (D A)) B) hm,
      J_nonneg n (D (D A)) B, A.ha,
      mul_le_mul_of_nonneg_left (price_order n A B) (show 0 ≤ s A+1 by positivity),
      mul_nonneg A.ha.le (J_nonneg n (D (D A)) B)]

lemma combine (h₁ : H n A (W B) ≤ 0) (h₂ : H n A (D B) ≤ 0)
    (h₃ : 0 ≤ L n (W A) B) (h₄ : 0 ≤ L n (D A) B) :
    0 ≤ L (n+1) A B ∧ H (n+1) A B ≤ 0 := by
  apply both
  rw [← sub_nonpos,identity]
  exact sub_nonpos.mpr (le_trans
    (sub_nonpos.mpr (le_trans (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (p_nonneg B) h₁)
      (mul_nonpos_of_nonneg_of_nonpos (q_nonneg B) h₂)) (mul_nonneg (p_nonneg (D A)) h₃)))
    (mul_nonneg (q_nonneg (D A)) h₄))

lemma separated (h : Good n) (ha : A.a+1 ≤ B.a) :
    0 ≤ L (n+1) A B ∧ H (n+1) A B ≤ 0 := by
  exact combine (h.upper (ha.trans (le_add_of_nonneg_right zero_le_one)))
    (h.upper ha) (h.lower ha) (h.lower ((le_add_of_nonneg_right zero_le_one).trans ha))

lemma next (sh : Below (n+1)) (h : Good n) : Good (n+1) := by
  constructor
  · intro A B ha
    rcases le_or_gt (A.a+1) B.a with high|low
    · exact (separated h high).1
    rcases (J_nonneg (n+1) (D A) B).eq_or_lt with he|he
    · exact lower_inactive he.symm
    have hh : 0 ≤ G (n+1) A (D B) := (gap_pos he).le.trans (G_fail _ _ _)
    exact (combine (h.upper (add_le_add_left ha 1)) (upper_inactive hh)
      (lower_win sh h ha low he) (h.lower ha)).1
  · intro A B ha
    exact (separated h ha).2

theorem good (sh : Below n) : Good n := by
  induction n with
  | zero => exact initial
  | succ n ih => exact next sh (ih (sh.cut (by omega)))

/-- The factor 1 + 1/s holds with no ordering of masses. For a comparison
from n+2 to n+1 pulls, only the conjecture up to n pulls is needed. -/
theorem descent (sh : Below n) (ha : A.a ≤ B.a) :
    (1+1/s A)*J n (D A) B ≤ J (n+1) A B := by
  have hs := s_pos A
  have h := (good sh).lower ha
  rw [L] at h
  field_simp
  linarith only [h]

theorem inactive (sh : Below n) (ha : A.a ≤ B.a) (h : G (n+1) A B ≤ 0) :
    G n (D A) B ≤ 0 := by
  have hb := descent sh ha
  have hs := s_pos A
  have h₀ : J (n+1) A B = 0 := max_eq_right h
  rw [h₀] at hb
  by_contra! h'
  rw [J_eq _ h'.le] at hb
  exact hb.not_gt (by positivity)

end
end BerryUniform.Contact
