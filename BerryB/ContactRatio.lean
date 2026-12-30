import BerryB.Minimum

/-! Positive parts at adjacent counts with an affine denominator. -/

namespace BerryUniform.Contact
noncomputable section

variable {A B Z : Arm} {n N : ℕ} {r : ℝ}

/-- Conjecture B only at strictly smaller indices. -/
def Below (N : ℕ) : Prop :=
  ∀ n : ℕ, n < N → ∀ A B : Arm, s A ≤ s B → p B ≤ p A → 0 ≤ G n A B

lemma Below.cut (h : Below N) (hn : n ≤ N) : Below n :=
  fun i hi => h i (lt_of_lt_of_le hi hn)

lemma Below.flip (h : Below N) (hn : n < N) (hs : s B ≤ s A) (hp : p A ≤ p B) :
    J n A B = 0 := by
  rw [J,G_swap,max_eq_right (neg_nonpos.mpr (h n hn B A hs hp))]

lemma price_order (n : ℕ) (A B : Arm) :
    negAvg n (W A) B ≤ negAvg n (D A) B :=
  add_le_add (mul_le_mul_of_nonneg_left (F_order _ _ _) (p_nonneg B))
    (mul_le_mul_of_nonneg_left (F_order _ _ _) (q_nonneg B))

lemma cost_nonneg (n : ℕ) (A B : Arm) : 0 ≤ negAvg n A B :=
  add_nonneg (mul_nonneg (p_nonneg B) (F_nonneg _ _ _))
    (mul_nonneg (q_nonneg B) (F_nonneg _ _ _))

lemma pos_nonneg (n : ℕ) (A B : Arm) : 0 ≤ posAvg n A B :=
  add_nonneg (mul_nonneg (p_nonneg A) (J_nonneg _ _ _))
    (mul_nonneg (q_nonneg A) (J_nonneg _ _ _))

lemma clip_ratio {d x y : ℝ} (hd : 0 < d) (h : (d+1)*x ≤ d*y) :
    (d+1)*max x 0 ≤ d*max y 0 := by
  rcases le_total x 0 with ht|ht
  · rw [max_eq_right ht,mul_zero]
    exact mul_nonneg hd.le (le_max_right _ _)
  · rw [max_eq_left ht]
    exact h.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hd.le)

/-- Both pairs share a child. Compare the averages without division. -/
lemma ratio_algebra {x z d l u v w : ℝ} (hd : 0 < d) (hl : 0 < l)
    (hx : x ≤ 1) (hz : 0 ≤ z)
    (he : (d+1)*(l+x) = d*(l+1+z))
    (h₁ : (l+1)*u ≤ l*v) (h₂ : (l+2)*v ≤ (l+1)*w) :
    (d+1)*(x*v+(1-x)*u) ≤ d*(z*w+(1-z)*v) := by
  have hh : (l+1)*(x*v+(1-x)*u) ≤ (l+x)*v := by
    linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hx)]
  have hi : (l+1+z)*v ≤ (l+1)*(z*w+(1-z)*v) := by
    linarith only [mul_le_mul_of_nonneg_left h₂ hz]
  apply le_of_mul_le_mul_left _ (show 0 < l+1 by positivity)
  have he' := congrArg (· * v) he
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ d+1 by positivity),
    mul_le_mul_of_nonneg_left hi hd.le,he']

def level (r : ℝ) (U : Arm) : ℝ := U.a - r*(s U+1)

/-- If the lower member has zero positive part at the threshold,
the ratio is nondecreasing above the threshold. -/
lemma adjacent_time (hy : r ≤ p B)
    (hstop : ∀ i k : ℕ, i+k = n → ∀ U : Arm, A.a ≤ U.a → s U = s A + k →
      level r U ≤ r → J i (D U) B = 0)
    (hpos : 0 < level r A) :
    (level r A+1)*J n (D A) B ≤ level r A*J n (W A) B := by
  induction n generalizing A with
  | zero =>
    rw [J,J,G_zero,G_zero]
    apply clip_ratio hpos
    have hh : (level r A+1)*p (D A) - level r A*p (W A) = r := by
      have := s_pos A
      rw [pD,pW,level]
      field_simp
      ring
    linarith only [hh,hy]
  | succ n ih =>
    rcases le_or_gt (level r A) r with h|h
    · rw [hstop _ 0 rfl _ le_rfl (by simp) h,mul_zero]
      exact mul_nonneg hpos.le (J_nonneg _ _ _)
    have hd : level r (D A) = level r A - r := by
      rw [level,level,sD]
      change A.a - _ = _
      ring
    have hw : level r (W A) = level r A - r + 1 := by
      rw [level,level,sW]
      change A.a+1 - _ = _
      ring
    have ihd := ih (A:=D A) (fun i k hi U eu es =>
      hstop i (k+1) (by omega) U (le_trans (show A.a ≤ (D A).a from le_rfl) eu)
      (by rw [es,sD];push_cast;ring)) (by rw [hd]; exact sub_pos.mpr h)
    have ihw := ih (A:=W A) (fun i k hi U eu es =>
      hstop i (k+1) (by omega) U (le_trans (show A.a ≤ (W A).a from le_add_of_nonneg_right zero_le_one) eu)
      (by rw [es,sW];push_cast;ring)) (by rw [hw]; linarith only [h])
    rw [hd] at ihd
    rw [hw,show level r A-r+1+1 = level r A-r+2 by ring] at ihw
    have he : (level r A+1)*(level r A-r+p (D A)) =
        level r A*(level r A-r+1+p (W A)) := by
      have := s_pos A
      rw [pD,pW,level]
      field_simp
      ring
    have ha : (level r A+1)*posAvg n (D A) B ≤ level r A*posAvg n (W A) B :=
      ratio_algebra hpos (sub_pos.mpr h) (p_lt _).le (p_nonneg _) he ihd ihw
    rw [J,J,G_succ,G_succ]
    apply clip_ratio hpos
    linarith only [ha,cost_nonneg n (D A) B,
      mul_le_mul_of_nonneg_left (price_order n A B) hpos.le]

lemma adjacent (hy : r ≤ p B)
    (hstop : ∀ i : ℕ, i ≤ n → ∀ U : Arm, A.a ≤ U.a → s A ≤ s U →
      level r U ≤ r → J i (D U) B = 0)
    (hpos : 0 < level r A) :
    (level r A+1)*J n (D A) B ≤ level r A*J n (W A) B := by
  refine adjacent_time hy ?_ hpos
  intro i k hi U eu es
  exact hstop i (by omega) U eu (es.symm ▸ le_add_of_nonneg_right (Nat.cast_nonneg k))

lemma adjacent_zero (n : ℕ) (A B : Arm) :
    (A.a+1)*J n (D A) B ≤ A.a*J n (W A) B := by
  have eq : level 0 A = A.a := by simp [level]
  rw [← eq]
  exact adjacent (p_nonneg B) (fun _ _ U _ _ h => by
    simp [level] at h; exact False.elim (U.ha.not_ge h)) (by rw [eq]; exact A.ha)

/-- A success-shape cutoff allows a slope close to the rival mean.
Once the lower point falls below the slope plus one step, it has both
at least as much mass and at most as large a mean as the rival. -/
lemma shifted (sh : Below (n+1)) (ha : B.a ≤ A.a)
    (hy : r ≤ p B) (hline : r * (s A + 2) ≤ p B * (s A + 1))
    (hpos : 0 < level r A) :
    (level r A+1)*J n (D A) B ≤ level r A*J n (W A) B := by
  refine adjacent hy ?_ hpos
  intro i hi U eu es h
  have hp : p (D U) ≤ p B := by
    have := s_pos U
    rw [pD,div_le_iff₀ (by positivity)]
    unfold level at h
    linarith only [h,hline,mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr es)]
  have hs : s B ≤ s (D U) := by
    apply le_of_mul_le_mul_left _ (p_pos B)
    have hxu : p (D U) * s (D U) = U.a := ps (D U)
    linarith only [ps B,hxu,ha,eu,mul_le_mul_of_nonneg_right hp (s_pos (D U)).le]
  exact sh.flip (by omega) hs hp

lemma double (sh : Below (n+1)) (ha : B.a ≤ A.a+1)
    (hy : p (D A) ≤ p B) :
    2*J n (D (W A)) B ≤ J n (W (W A)) B := by
  have hs := s_pos A
  let r := A.a/(s A+2)
  have he : level r (W A) = 1 := by
    rw [level,sW]
    change A.a+1 - r*(s A+1+1) = _
    unfold r
    field_simp
    ring
  have hy' : r ≤ p (D A) := by
    rw [pD]
    exact div_le_div_of_nonneg_left A.ha.le (by positivity) (by linarith)
  have hl : r*(s (W A)+2) ≤ p B*(s (W A)+1) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hy (by have := s_pos (W A); positivity))
    rw [sW,pD]
    unfold r
    field_simp
    linarith only [A.ha]
  have h := shifted (A:=W A) (B:=B) sh ha (hy'.trans hy) hl (by rw [he]; norm_num)
  rw [he] at h
  linarith only [h]

end
end BerryUniform.Contact
