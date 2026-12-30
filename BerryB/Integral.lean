import BerryB.Minimum

/-!
When the success shapes differ by an integer the open strip between
zero and one cannot occur, even after arbitrary observations. This gives
a strict comparison with a known failure at every horizon.

The one-step comparison builds on Liuning Peng's Bound and Barrier arguments.
The exchange and coordinate lemmas are the OMA R3 ones.
-/

namespace BerryUniform.Integral

open OMA.S_finance_berry_two_armed_bandit

noncomputable section

variable {A B C Y : Arm} {m n : ℕ}

/-- Strict improvement for the two success children suffices. For a failure
of A we only need the clipped comparison, not the signed one. -/
lemma four (hp : p A ≤ p C)
    (hw : G m (W A) B < G n (W C) B)
    (hd : J m (D A) B ≤ J n (D C) B)
    (hy : G m A (W B) < G n C (W B))
    (hz : G m A (D B) ≤ G n C (D B)) :
    G (m+1) A B < G (n+1) C B := by
  have ha : G m A (W B) ≤ G m (W A) B :=
    (G_anti m A (B:=B) (C:=W B) (le_add_of_nonneg_right zero_le_one) le_rfl).trans
      (G_mono m (A:=A) (C:=W A) B (le_add_of_nonneg_right zero_le_one) le_rfl)
  have he : p A * J m (W A) B - p B * F m A (W B) <
      p A * J n (W C) B - p B * F n C (W B) := by
    rcases lt_or_ge 0 (G n (W C) B) with hm|hm
    · have hJ : J m (W A) B < J n (W C) B := by
        rw [J_eq n hm.le]
        exact max_lt hw hm
      have hF : p B * F n C (W B) ≤ p B * F m A (W B) :=
        mul_le_mul_of_nonneg_left (max_le_max_right _ (neg_le_neg hy.le)) (p_nonneg B)
      linarith only [hF,mul_lt_mul_of_pos_left hJ (p_pos A)]
    · have hneg := ha.trans_lt (hw.trans_le hm)
      have hF : F n C (W B) < F m A (W B) := by
        rw [F,F,max_eq_left (neg_nonneg.mpr hneg.le)]
        exact max_lt (neg_lt_neg hy) (neg_pos.mpr hneg)
      have hJ : p A * J m (W A) B ≤ p A * J n (W C) B :=
        mul_le_mul_of_nonneg_left (max_le_max_right _ hw.le) (p_nonneg A)
      linarith only [hJ,mul_lt_mul_of_pos_left hF (p_pos B)]
  have hd' := mul_le_mul_of_nonneg_left hd (q_nonneg A)
  have hz' : (1-p B) * F n C (D B) ≤ (1-p B) * F m A (D B) :=
    mul_le_mul_of_nonneg_left (max_le_max_right _ (neg_le_neg hz)) (q_nonneg B)
  rw [G_succ,G_succ,posAvg,posAvg,negAvg,negAvg]
  linarith only [he,hd',hz',mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr (J_order n C B))]

lemma win_strict (n : ℕ) (A B : Arm) : G n A B < G n (W A) B := by
  induction n generalizing A B with
  | zero => rw [G_zero,G_zero]; exact sub_lt_sub_right (p_ltW A) _
  | succ n ih =>
    exact four (p_ltW A).le (ih (W A) B) (max_le_max_right _ (ih (D A) B).le)
      (ih A (W B)) (ih A (D B)).le

lemma separation (ha : B.a+1 ≤ A.a) (hb : A.b ≤ B.b) (n : ℕ) :
    J n (D A) B < G (n+1) A B := by
  have hw : 0 ≤ G n A (W B) := by
    rw [G_swap]
    exact neg_nonneg.mpr (G_bad n ha hb)
  have hd : 0 ≤ G n A (D B) := hw.trans
    (G_anti n A (le_add_of_nonneg_right zero_le_one) (le_add_of_nonneg_right zero_le_one))
  have h : 0 ≤ G n A B := hw.trans (G_anti n A (le_add_of_nonneg_right zero_le_one) le_rfl)
  have hw' : J n (D A) B < J n (W A) B := by
    have hh := win_strict n A B
    rw [J_eq n (h.trans hh.le)]
    exact max_lt (lt_of_le_of_lt
      (G_mono n (A:=D A) (C:=A) B le_rfl (le_add_of_nonneg_right zero_le_one)) hh) (h.trans_lt hh)
  rw [G_succ,negAvg,F_eq n hw,F_eq n hd,mul_zero,mul_zero,add_zero,sub_zero,posAvg]
  linarith only [mul_lt_mul_of_pos_left hw' (p_pos A)]

lemma one (ho : s A ≤ s B) : G 0 (D A) B < G 1 A B := by
  have he : p A - p (D A) = p A/(s A+1) := by
    have := s_pos A
    rw [pD]
    unfold p
    field_simp
    ring
  have hp : 0 ≤ posAvg 0 A B := add_nonneg
    (mul_nonneg (p_nonneg A) (J_nonneg _ _ _)) (mul_nonneg (q_nonneg A) (J_nonneg _ _ _))
  rw [G_succ,G_zero]
  rcases le_total (p A) (p B) with hy|hy
  · have hw : F 0 A (W B) = p (W B) - p A := by
      rw [F,G_zero,neg_sub,max_eq_left (sub_nonneg.mpr (hy.trans (p_ltW B).le))]
    have hd : F 0 A (D B) = max (p A - p (D B)) 0 - (p A - p (D B)) := by
      rw [F_J,J,G_zero]
    have h₀ := p_pos A
    have h₁ := s_pos B
    have h₂ := s_pos A
    have high : p A-p (D B) ≤ p A/(s B+1) := by
      rw [pD,sub_le_iff_le_add,← add_div,le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right hy h₁.le,ps B]
    have hmax : max (p A-p (D B)) 0 ≤ p A/(s A+1) :=
      (max_le high (by positivity)).trans (div_le_div_of_nonneg_left h₀.le
        (by positivity) (add_le_add_left ho 1))
    have hr : (1-p B)*max (p A-p (D B)) 0 < p A/(s A+1) :=
      (mul_le_mul_of_nonneg_left hmax (q_nonneg B)).trans_lt
        (mul_lt_of_lt_one_left (by positivity) (sub_lt_self _ (p_pos B)))
    rw [negAvg,hw,hd]
    linarith only [p_avg B,he,hp,hr]
  · have hp' : p A-p B ≤ posAvg 0 A B := by
      have hh (X : Arm) : p X-p B ≤ J 0 X B := by rw [J,G_zero]; exact le_max_left _ _
      unfold posAvg
      linarith only [p_avg A,mul_le_mul_of_nonneg_left (hh (W A)) (p_nonneg A),
        mul_le_mul_of_nonneg_left (hh (D A)) (q_nonneg A)]
    have hd : F 0 A (D B) = 0 := by
      apply F_eq
      rw [G_zero]
      exact sub_nonneg.mpr ((pD_lt B).le.trans hy)
    have hw : F 0 A (W B) < 1/(s A+1) := by
      have ha := s_pos A
      have hb := s_pos B
      have hw : p (W B)-p B < 1/(s B+1) := by
        rw [pW,sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', ← sub_div, div_lt_iff₀ (by positivity)]
        linarith only [ps B,p_pos B]
      rw [F,G_zero,neg_sub]
      refine max_lt ?_ (by positivity)
      exact (sub_le_sub_left hy _).trans_lt (hw.trans_le
        (one_div_le_one_div_of_le (by positivity) (add_le_add_left ho 1)))
    have hh := (mul_le_mul_of_nonneg_right hy (F_nonneg 0 A (W B))).trans_lt
      (mul_lt_mul_of_pos_left hw (p_pos A))
    rw [negAvg,hd,mul_zero,add_zero]
    rw [mul_one_div] at hh
    linarith only [hp',hh,he]

/-- At every remaining horizon, a failure on the first arm followed by one
fewer observation strictly decreases the signed gap. The hypotheses allow
positive real shapes with integral success difference and A.b ≤ B.b. -/
theorem descent (n : ℕ) (hz : ∃ k : ℤ, A.a - B.a = k) (hb : A.b ≤ B.b) :
    G n (D A) B < G (n+1) A B := by
  induction n generalizing A B with
  | zero =>
    obtain ⟨k,hk⟩ := hz
    rcases le_or_gt k 0 with h|h
    · have h' : (k : ℝ) ≤ 0 := by exact_mod_cast h
      exact one (by unfold s; linarith only [hk,h',hb])
    · have h' : (1:ℝ) ≤ k := by exact_mod_cast (show (1:ℤ) ≤ k by omega)
      exact (le_max_left _ _).trans_lt (separation (by linarith only [hk,h']) hb 0)
  | succ n ih =>
    obtain ⟨k,hk⟩ := hz
    rcases le_or_gt k 0 with h|h
    · have h' : (k : ℝ) ≤ 0 := by exact_mod_cast h
      have ha : A.a ≤ B.a := by linarith only [hk,h']
      have hw : G n (W (D A)) B < G (n+1) (W A) B := by
        exact ih (A:=W A) (B:=B) ⟨k+1, by
          change A.a+1-B.a = ((k+1:ℤ):ℝ)
          push_cast
          linarith only [hk]⟩ hb
      have hd : J n (D (D A)) B ≤ J (n+1) (D A) B := by
        rcases le_or_gt (A.b+1) B.b with h₁|h₁
        · exact max_le_max_right _ (ih (A:=D A) (B:=B) ⟨k,hk⟩ h₁).le
        · exact max_le ((G_bad n (A:=D (D A)) (B:=B) ha
            (h₁.le.trans (le_add_of_nonneg_right zero_le_one))).trans
            (J_nonneg _ _ _)) (J_nonneg _ _ _)
      have hy : G n (D A) (W B) < G (n+1) A (W B) := by
        exact ih (A:=A) (B:=W B) ⟨k-1, by
          change A.a-(B.a+1) = ((k-1:ℤ):ℝ)
          push_cast
          linarith only [hk]⟩ hb
      have hz : G n (D A) (D B) < G (n+1) A (D B) :=
        ih (A:=A) (B:=D B) ⟨k,hk⟩ (hb.trans (le_add_of_nonneg_right zero_le_one))
      exact four (pD_lt A).le hw hd hy hz.le
    · have h' : (1:ℝ) ≤ k := by exact_mod_cast (show (1:ℤ) ≤ k by omega)
      exact (le_max_left _ _).trans_lt (separation (by linarith only [hk,h']) hb (n+1))

lemma clipped (n : ℕ) (hz : ∃ k : ℤ, A.a - B.a = k) (hs : s A ≤ s B) :
    J n (D A) B ≤ J (n+1) A B := by
  rcases le_or_gt A.b B.b with hb|hb
  · exact max_le_max_right _ (descent n hz hb).le
  · have ha : A.a ≤ B.a := by unfold s at hs; linarith only [hs,hb]
    exact max_le ((G_bad n (A:=D A) (B:=B) ha
      (hb.le.trans (le_add_of_nonneg_right zero_le_one))).trans
      (J_nonneg _ _ _)) (J_nonneg _ _ _)

/-- The price of the rival's next observation is strictly smaller than
the weighted spread if the failure child is nonnegative, ties included. -/
theorem price (n : ℕ) (hz : ∃ k : ℤ, A.a - B.a = k) (hb : A.b ≤ B.b)
    (hd : 0 ≤ G n (D A) B) :
    negAvg n A B < p A * (J n (W A) B - J n (D A) B) := by
  have h := descent n hz hb
  rw [G_succ,posAvg,← J_eq n hd] at h
  linarith only [h]

end
end BerryUniform.Integral
