import UniformTwo

/-!
# A quantitative comparison and the exact tie cases

For n further pulls the lower bound is the chance of n wins on A times
the difference of the two success-only posterior means at depth n.
We keep one nonnegative term through the matched-history comparison.
-/

namespace BerryUniform
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (avg_le)
noncomputable section

variable {m n : ℕ} {R A B C U Y : Arm}

lemma allShort (n : ℕ) : Short n := by
  intro m _ A B ho he hb
  exact sub_nonneg.mpr (uniform_two m _ _ _ _ A.ha A.hb B.ha B.hb ho he hb)

/-- One extra pull is too short to reverse the effect of this failure. -/
lemma two_after_loss (hy : p A ≤ p B) : G 1 (D A) B ≤ 0 := by
  have hp := p_pos A
  have hs := s_pos A
  have hu := p_pos (D A)
  have he : p (D A) / s A = p A - p (D A) := by
    rw [pD]
    unfold p
    field_simp
    ring
  have hw : p (W (D A)) - p B ≤ 1 / s A := by
    have hh : p (W (D A)) ≤ p (D A) + 1 / s A := by
      rw [pW, sD]
      change (A.a+1)/(s A+1+1) ≤ _
      calc
        _ ≤ (A.a+1)/(s A+1) := div_le_div_of_nonneg_left
          (by have := A.ha; positivity) (by positivity) (by linarith)
        _ ≤ _ := by
          rw [add_div, pD]
          exact add_le_add le_rfl (one_div_le_one_div_of_le hs (by linarith))
    linarith only [hh, pD_lt A, hy]
  have hi : J 0 (W (D A)) B ≤ 1 / s A := by
    rw [J, G_zero]
    exact max_le hw (by positivity)
  have hd : J 0 (D (D A)) B = 0 := by
    rw [J, G_zero]
    exact max_eq_right (sub_nonpos.mpr
      ((pD_lt (D A)).le.trans ((pD_lt A).le.trans hy)))
  have hp' : posAvg 0 (D A) B ≤ p A - p (D A) := by
    rw [posAvg, hd, mul_zero, add_zero, ← he]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hi hu.le
  have hn : p B - p (D A) ≤ negAvg 0 (D A) B := by
    have bnd (Y : Arm) : p Y - p (D A) ≤ F 0 (D A) Y := by
      rw [F, G_zero, neg_sub]
      exact le_max_left _ _
    unfold negAvg
    linarith only [p_avg B, mul_le_mul_of_nonneg_left (bnd (W B)) (p_nonneg B),
      mul_le_mul_of_nonneg_left (bnd (D B)) (q_nonneg B)]
  rw [G_succ]
  linarith only [hp', hn, hy]

/-- At the comparison where the success cost matters, the small-mean
condition follows from the budget. This also covers the short horizons. -/
lemma small_at_contact {η : ℝ} (hη : η ≤ 1) (hpos : 0 < η) (hs : A.a+η ≤ B.a)
    (hb : p A * ((m:ℝ)+1+(s B-s A)) ≤ 1+η)
    (hy : p A ≤ p B) (hg : 0 < G m (D A) B) : p A ≤ 2/5 := by
  have hm : 2 ≤ m := by
    by_contra! h
    rcases (show m = 0 ∨ m = 1 by omega) with hz|hz
    · rw [hz, G_zero] at hg
      linarith only [hg, pD_lt A, hy]
    · rw [hz] at hg
      exact hg.not_ge (two_after_loss hy)
  have hf : A.b + 1 < B.b := by
    by_contra! h
    exact hg.not_ge (G_bad m (show (D A).a ≤ B.a by
      change A.a ≤ B.a
      linarith only [hs,hpos]) h)
  have hmr : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hr : 4 + η ≤ (m:ℝ) + 1 + (s B-s A) := by
    unfold s
    linarith only [hmr,hf,hs]
  by_contra! hp
  linarith only [hb,hη,mul_le_mul_of_nonneg_left hr (p_nonneg A),
    mul_lt_mul_of_pos_right hp (by linarith only [hpos] : 0 < 4 + η)]

lemma Track.contact (h : Track R A C) (hr : Room (m+1) R C R) (hg : 0 < G m (D R) A)
    (ho : s R < s A) : p R ≤ 2/5 := by
  have he : R.a < A.a := by
    have hh := mul_le_mul_of_nonneg_right (h.above.trans h.mean) (s_pos A).le
    linarith only [hh,ps A,ps R,mul_lt_mul_of_pos_left ho (p_pos R)]
  refine small_at_contact (η := min 1 (A.a-R.a)) (min_le_left _ _)
    (lt_min one_pos (sub_pos.mpr he)) ?_ ?_ (h.above.trans h.mean) hg
  · linarith only [min_le_right (1:ℝ) (A.a-R.a)]
  · unfold Room at hr
    rw [Nat.cast_succ] at hr
    rw [← sub_le_iff_le_add']
    apply le_min
    · linarith only [hr,mul_nonneg (p_nonneg R) (sub_nonneg.mpr h.ord)]
    · linarith only [hr,h.success,h.same]

lemma Track.free (h : Track R A C) (sh : Short n) (hn : m+1 < n) (hr : Room (m+1) R C R)
    (hg : 0 < posAvg m A R - p R * F m A (W R)) : F m A (D R) = 0 := by
  rcases le_or_gt (G m (D R) A) 0 with hz|hz
  · rw [F_swap]
    exact max_eq_right hz
  have ho : s R < s A := by
    by_contra! hle
    have hh : s A ≤ s (D R) := by rw [sD]; linarith only [hle]
    have hb : (m:ℝ) * p (D R) ≤ 2 := by
      unfold Room at hr
      rw [Nat.cast_succ] at hr
      have h₁ := mul_le_mul_of_nonneg_left (pD_lt R).le (Nat.cast_nonneg (α:=ℝ) m)
      have h₂ := mul_le_mul_of_nonneg_left h.length (p_nonneg R)
      linarith only [hr,h₁,h₂,p_pos R]
    rw [G_swap] at hz
    exact hz.not_ge (neg_nonpos.mpr
      (sh m (by omega) A _ hh ((pD_lt R).le.trans (h.above.trans h.mean)) hb))
  exact h.nocost sh hn hr (h.contact hr hz ho) hg

lemma Track.weak (h : Track R A C) (sh : Short n) (hn : m < n)
    (hr : Room m R C R) : J m C R ≤ J m A R := by
  induction m generalizing A C with
  | zero =>
    apply max_le_max_right
    rw [G_zero,G_zero]
    exact sub_le_sub h.mean le_rfl
  | succ m ih =>
    have hn' : m < n := by omega
    have hw : J m (W C) R ≤ J m (W A) R := ih h.win hn' hr.aw
    have hd : J m (D C) R ≤ J m (D A) R := by
      rcases le_or_gt (p R) (p (D C)) with hq|hq
      · exact ih (h.fail hq) hn' hr.af
      · rw [h.cross sh hn' hr.af (.inl rfl) hq]
        exact J_nonneg _ _ _
    have h₁ : posAvg m C R ≤ posAvg m A R :=
      avg_le (p_nonneg C) (p_lt C).le h.mean hw hd (J_order m A R)
    have h₂ : F m A (W R) ≤ F m C (W R) :=
      max_le_max_right _ (neg_le_neg (h.gap sh hn' hr.bw ⟨(sW R).ge,le_rfl⟩))
    have h₃ : G (m+1) C R ≤ posAvg m A R - p R * F m A (W R) := by
      rw [G_succ]
      exact sub_le_sub h₁ ((mul_le_mul_of_nonneg_left h₂ (p_nonneg R)).trans (F_cost _ _ _))
    refine max_le ?_ (J_nonneg _ _ _)
    rcases le_or_gt (G (m+1) C R) 0 with hz|hz
    · exact hz.trans (J_nonneg _ _ _)
    · refine h₃.trans (le_trans ?_ (show G (m+1) A R ≤ J (m+1) A R from le_max_left _ _))
      rw [G_succ,negAvg,h.free sh hn hr (hz.trans_le h₃),mul_zero,add_zero]


lemma loss_all (sh : Short n) (hn : m < n) (ho : s A ≤ s R) (he : p A = p R)
    (hy : Played R Y) (hr : Room m R R Y) :
    F m A Y ≤ F m R Y := by
  induction m generalizing Y with
  | zero =>
    unfold F
    rw [G_zero,G_zero,he]
  | succ m ih =>
    have hv : s R ≤ s Y := by linarith only [hy.length]
    have hn' : m < n := by omega
    rcases le_or_gt (p R) (p Y) with hμ|hμ
    · have budget : p R * ((m:ℝ)+1+(s Y-s R)) ≤ 1 + 1 := by
        unfold Room at hr
        rw [Nat.cast_succ] at hr
        linarith only [hr]
      have h₁ : negAvg m A Y ≤ negAvg m R Y :=
        add_le_add (mul_le_mul_of_nonneg_left (ih hn' hy.win hr.bw) (p_nonneg Y))
          (mul_le_mul_of_nonneg_left (ih hn' hy.fail hr.bf) (q_nonneg Y))
      have h₂ : p R * J m (W R) Y ≤ p A * J m (W A) Y := by
        rw [he]
        exact mul_le_mul_of_nonneg_left (max_le_max_right _
          ((first_track ho he).gap sh hn' hr.aw hy)) (p_nonneg R)
      have h₃ : -G (m+1) A Y ≤ negAvg m R Y - p R * J m (W R) Y := by
        rw [G_succ]
        unfold posAvg
        linarith only [h₁,h₂,mul_nonneg (q_nonneg A) (J_nonneg m (D A) Y)]
      refine max_le (h₃.trans ?_) (F_nonneg _ _ _)
      rcases le_or_gt (G m (D R) Y) 0 with hg|hg
      · refine le_trans ?_ (show -G (m+1) R Y ≤ F (m+1) R Y from le_max_left _ _)
        rw [G_succ]
        unfold posAvg
        rw [show J m (D R) Y = 0 from max_eq_right hg]
        exact le_of_eq (by ring)
      · have hp := small_at_contact le_rfl one_pos hy.success budget hμ hg
        have hh : Domain m 1 R Y := ⟨hv,hp,one_pos,le_rfl,hy.success,budget⟩
        exact le_trans (sub_nonpos.mpr (below_cost sh hn hh hμ hg)) (F_nonneg _ _ _)
    · have hb : (↑(m+1:ℕ):ℝ)*p Y ≤ 2 := by
        unfold Room at hr
        have h₀ := mul_nonneg (p_nonneg R) (sub_nonneg.mpr hv)
        have h₁ := mul_le_mul_of_nonneg_left hμ.le (Nat.cast_nonneg (α:=ℝ) (m+1))
        linarith only [hr,h₀,h₁]
      rw [F_eq _ (sh _ hn A Y (ho.trans hv) (hμ.le.trans_eq he.symm) hb)]
      exact F_nonneg _ _ _



/-- Probability of the all-success record, including the empty record. -/
def wins : ℕ → Arm → ℝ
  | 0, _ => 1
  | k+1, X => p X * wins k (W X)

/-- Posterior mean on the same record. -/
def top (k : ℕ) (X : Arm) : ℝ := (X.a + k) / (s X + k)

lemma wins_pos (k : ℕ) (X : Arm) : 0 < wins k X := by
  induction k generalizing X with
  | zero => exact one_pos
  | succ k ih => exact mul_pos (p_pos X) (ih (W X))

lemma top_next (k : ℕ) (X : Arm) : top (k+1) X = top k (W X) := by
  rw [top, top, sW, Nat.cast_succ]
  change (X.a + ((k:ℝ)+1)) / _ = (X.a+1+k) / _
  rw [show X.a + ((k:ℝ)+1) = X.a+1+k by ring, show s X + ((k:ℝ)+1) = s X+1+k by ring]

def bonus (k : ℕ) (X Y : Arm) : ℝ := wins k X * (top k X - top k Y)

lemma bonus_zero (X Y : Arm) : bonus 0 X Y = p X - p Y := by
  simp [bonus, wins, top, p]

lemma bonus_next (k : ℕ) (X Y : Arm) :
    bonus (k+1) X Y = p X * bonus k (W X) (W Y) := by
  rw [bonus, wins, top_next, top_next, bonus, mul_assoc]

lemma weighted_step {r q x u y v z : ℝ} (h : r ≤ q) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hx : x+z ≤ u) (hy : y ≤ v) (ho : y ≤ x) :
    r*x + (1-r)*y + q*z ≤ q*u + (1-q)*v := by
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ho),
    mul_le_mul_of_nonneg_left hx hq, mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hq')]

/-- After only successes the actual arm has no extra failures.
The reference arm, after a loss, cannot collect a positive competing term. -/
lemma free_streak (h : Track R A C) (hr : Room (m+1) R C R) (hu : p R ≤ p U)
    (hb : U.b ≤ R.b) : F m U (D R) = 0 := by
  apply F_eq
  rcases le_or_gt (s U) (s R) with ho|ho
  · have hh : s U ≤ s (D R) := by rw [sD]; linarith only [ho]
    apply allShort (m+1) m (Nat.lt_succ_self m) U _ hh ((pD_lt R).le.trans hu)
    unfold Room at hr
    rw [Nat.cast_succ] at hr
    linarith only [hr, mul_le_mul_of_nonneg_left (pD_lt R).le (Nat.cast_nonneg (α:=ℝ) m),
      mul_le_mul_of_nonneg_left h.length (p_nonneg R), p_pos R]
  · have ha : R.a ≤ U.a := by
      unfold s at ho
      linarith only [hb,ho]
    rw [G_swap]
    exact neg_nonneg.mpr (G_bad m (show (D R).a ≤ U.a from ha)
      (hb.trans (le_add_of_nonneg_right zero_le_one)))

/-- A successful record can be followed down to the terminal comparison.
U has the same mass as the lowered-mean arm A. The reference record C
is produced from R by the same number of successes. -/
lemma Track.streak (h : Track R A C) (hr : Room m R C R)
    (hc : C.b = R.b) (hu : s U = s A) (ha : A.a ≤ U.a) (hb : U.b ≤ R.b) :
    J m C R + bonus m U C ≤ J m U R := by
  induction m generalizing A C U with
  | zero =>
    rw [bonus_zero,J,J,G_zero,G_zero,max_eq_left (sub_nonneg.mpr h.above)]
    exact le_trans (le_of_eq (by ring)) (le_max_left (p U-p R) 0)
  | succ m ih =>
    have sh := allShort (m+1)
    have hn := Nat.lt_succ_self m
    have hu' : U.b ≤ A.b := by unfold s at hu; linarith only [hu,ha]
    have hm : p C ≤ p U := h.mean.trans (by
      unfold p
      rw [hu]
      exact div_le_div_of_nonneg_right ha (s_pos A).le)
    have hw : J m (W C) R + bonus m (W U) (W C) ≤ J m (W U) R :=
      ih h.win hr.aw hc (by rw [sW,sW,hu]) (add_le_add_left ha 1) hb
    have hd : J m (D C) R ≤ J m (D U) R := by
      rcases le_or_gt (p R) (p (D C)) with hq|hq
      · refine ((h.fail hq).weak sh hn hr.af).trans ?_
        exact max_le_max_right _ (G_mono m R ha (add_le_add_left hu' 1))
      · rw [h.cross sh hn hr.af (.inl rfl) hq]
        exact J_nonneg _ _ _
    have h₁ : posAvg m C R + bonus (m+1) U C ≤ posAvg m U R := by
      rw [bonus_next]
      exact weighted_step hm (p_nonneg U) (p_lt U).le hw hd (J_order m C R)
    have h₂ : F m U (W R) ≤ F m C (W R) := by
      apply max_le_max_right
      exact neg_le_neg ((h.gap sh hn hr.bw ⟨(sW R).ge,le_rfl⟩).trans
        (G_mono m (W R) ha hu'))
    have h₃ : negAvg m U R ≤ negAvg m C R := by
      rw [negAvg,free_streak h hr (h.above.trans hm) hb,mul_zero,add_zero]
      exact (mul_le_mul_of_nonneg_left h₂ (p_nonneg R)).trans (F_cost _ _ _)
    have h₄ : 0 ≤ G (m+1) C R := by
      rw [G_swap]
      exact neg_nonneg.mpr (G_bad _ (by have := h.success; linarith) hc.le)
    rw [J_eq _ h₄]
    refine le_trans ?_ (show G (m+1) U R ≤ J (m+1) U R from le_max_left _ _)
    rw [G_succ,G_succ]
    linarith only [h₁,h₃]

/-- The nonasymptotic lower bound. No equality of means is required. -/
theorem quantitative (n : ℕ) (U R : Arm) (ho : s U ≤ s R)
    (he : p R ≤ p U) (hb : (n:ℝ) * p R ≤ 2) : bonus n U R ≤ G n U R := by
  cases n with
  | zero => rw [bonus_zero,G_zero]
  | succ m =>
    have sh := allShort (m+1)
    have hn := Nat.lt_succ_self m
    obtain ⟨A,hs,hy,ha,hu⟩ := lower_arm he
    have hb' : U.b ≤ R.b := by
      have hh := mul_le_mul (sub_le_sub_left he 1) ho (s_pos U).le (q_nonneg R)
      linarith only [hh,ps U,ps R,show s U = U.a+U.b from rfl,show s R = R.a+R.b from rfl]
    have hr : Room (m+1) R R R := by
      unfold Room
      rw [sub_self,add_zero,zero_add,mul_comm]
      exact hb
    have hr' := first_track (hs.le.trans ho) hy
    have hw : J m (W R) R + bonus m (W U) (W R) ≤ J m (W U) R :=
      hr'.streak hr.aw rfl (by rw [sW,sW,hs]) (add_le_add_left ha 1) hb'
    have h₂ := loss_all sh hn (hs.le.trans ho) hy ⟨(sW R).ge,le_rfl⟩ hr.bw
    have hy' : F m U (W R) ≤ F m R (W R) :=
      le_trans (max_le_max_right _ (neg_le_neg (G_mono m (W R) ha hu))) h₂
    rw [F_swap m R (W R)] at hy'
    have hf : 0 ≤ G m U (D R) := by
      have h₀ : s U ≤ s (D R) := by rw [sD]; linarith only [ho]
      refine sh m hn U _ h₀ ((pD_lt R).le.trans he) ?_
      rw [Nat.cast_succ] at hb
      exact (mul_le_mul_of_nonneg_left (pD_lt R).le (Nat.cast_nonneg m)).trans
        (by linarith only [hb,p_pos R])
    rw [G_succ,posAvg,negAvg,F_eq m hf,bonus_next]
    linarith only [mul_le_mul_of_nonneg_left hw (p_nonneg U),
      mul_le_mul_of_nonneg_left hy' (p_nonneg R),
      mul_le_mul_of_nonneg_right he (J_nonneg m (W R) R),
      mul_nonneg (q_nonneg U) (J_nonneg m (D U) R)]


lemma top_diff (n : ℕ) (X Y : Arm) :
    top n X - top n Y =
      ((p X-p Y)*s X*(s Y+n) + n*(1-p Y)*(s Y-s X)) /
        ((s X+n)*(s Y+n)) := by
  have hx := s_pos X
  have hy := s_pos Y
  unfold top
  rw [← ps X, ← ps Y]
  field_simp
  ring

lemma bonus_strict (n : ℕ) (X Y : Arm) (ho : s X ≤ s Y) (he : p Y ≤ p X)
    (h : p Y < p X ∨ (0 < n ∧ s X < s Y)) : 0 < bonus n X Y := by
  have hx := s_pos X
  have hy := s_pos Y
  have hq := q_pos Y
  have hm := sub_nonneg.mpr he
  have hd := sub_nonneg.mpr ho
  rw [bonus, top_diff]
  apply mul_pos (wins_pos n X)
  apply div_pos _ (by positivity)
  rcases h with hp|⟨hn,hs⟩
  · have := sub_pos.mpr hp
    exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  · have := sub_pos.mpr hs
    exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)

/-- Equality occurs precisely for one pull at equal means or identical priors. -/
theorem tie_iff (n : ℕ) (X Y : Arm) (ho : s X ≤ s Y)
    (he : p Y ≤ p X) (hb : (n:ℝ) * p Y ≤ 2) :
    G n X Y = 0 ↔ p X = p Y ∧ (n = 0 ∨ s X = s Y) := by
  constructor
  · intro h
    have hh := quantitative n X Y ho he hb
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

/-- Same lower bound written directly over the four positive real shapes.
The event probability is defined recursively by wins. -/
theorem gap_lower (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ho : a+b ≤ c+d) (he : c/(c+d) ≤ a/(a+b)) (hr : (n:ℝ)*(c/(c+d)) ≤ 2) :
    wins n ⟨a,b,ha,hb⟩ * ((a+n)/(a+b+n) - (c+n)/(c+d+n)) ≤
      pullFirst n a b c d - pullSecond n a b c d :=
  quantitative n ⟨a,b,ha,hb⟩ ⟨c,d,hc,hd⟩ ho he hr

end
end BerryUniform
