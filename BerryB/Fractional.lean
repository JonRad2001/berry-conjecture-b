import BerryB.Base

/-!
Sharpness of the step size in the indifference test.
At two total pulls no fixed strictly fractional step can replace
a full success uniformly. The full step is strictly positive in
the very same examples. This concerns an attempted interpolation.
-/

namespace BerryUniform.Fractional
noncomputable section

/-- Two total pulls, using means and masses. -/
def one (x S y T : ℝ) :=
  x*max ((x*S+1)/(S+1)-y) 0 + (1-x)*max (x*S/(S+1)-y) 0 -
    (y*max ((y*T+1)/(T+1)-x) 0 + (1-y)*max (y*T/(T+1)-x) 0)

lemma one_eq (A B : Arm) : G 1 A B = one (p A) (s A) (p B) (s B) := by
  rw [G_succ,posAvg,negAvg,F_swap,F_swap,J,J,J,J,G_zero,G_zero,G_zero,G_zero,
    pW,pW,pD,pD,one,ps,ps]

def change (x S z : ℝ) := x+z*(1-x)/S
def observe (y T z : ℝ) := (y*T+z)/(T+z)

def trial (x S y T z : ℝ) :=
  x * one (change x S z) S y T + y * one x S (observe y T z) (T+z)

variable {x S y T z : ℝ}

structure Data (x S y T : ℝ) : Prop where
  hx : 0 < x
  small : x < 1 / 4
  hs : 1 < S
  ht : S < T
  hy : x < y
  hy' : y < 1
  mass : (1-x)*T = (1+x)*(S+1)
  odds : y*T = x*(T+1)

namespace Data

lemma posS (d : Data x S y T) : 0 < S := lt_trans one_pos d.hs
lemma posT (d : Data x S y T) : 0 < T := d.posS.trans d.ht
lemma posY (d : Data x S y T) : 0 < y := d.hx.trans d.hy
lemma xlt (d : Data x S y T) : x < 1 := d.hy.trans d.hy'
lemma diff (d : Data x S y T) : (y-x)*T = x := by linarith only [d.odds]

lemma win (d : Data x S y T) :
    (x*S+1)/(S+1) = x+(1+x)/T := by
  have hs := d.posS
  have ht := d.posT
  field_simp
  linarith only [d.mass]

lemma win' (d : Data x S y T) : (y*T+1)/(T+1) = x+1/(T+1) := by
  have ht := d.posT
  rw [d.odds,add_div,mul_div_cancel_right₀ _ (by positivity)]

lemma lose (d : Data x S y T) : y*T/(T+1) = x := by
  have ht := d.posT
  rw [d.odds,mul_div_cancel_right₀ _ (by positivity)]

lemma obs (d : Data x S y T) (hz : 0 ≤ z) :
    (observe y T z-y)*(T+z) = z*(1-y) := by
  have ht := d.posT
  rw [sub_mul,observe,div_mul_cancel₀ _ (by positivity)]
  ring

lemma obs_pos (d : Data x S y T) (hz : 0 ≤ z) : y ≤ observe y T z := by
  have ht := d.posT
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left
    ((d.obs hz).symm ▸ (mul_nonneg hz (sub_nonneg.mpr d.hy'.le))) (show 0 < T+z by positivity))

lemma obs_lt (d : Data x S y T) (hz : 0 ≤ z) : observe y T z < 1 := by
  have ht := d.posT
  rw [observe,div_lt_one (by positivity)]
  linarith only [mul_lt_mul_of_pos_right d.hy' ht]

lemma above (d : Data x S y T) (hz : 0 ≤ z) (hu : z ≤ 1) :
    observe y T z ≤ (x*S+1)/(S+1) := by
  have ht := d.posT
  have hx := d.hx
  rw [d.win,observe,d.odds,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ ht
  have h : (1+x)/T * T = 1+x := div_mul_cancel₀ _ ht.ne'
  linarith only [mul_le_mul_of_nonneg_right hu ht.le,
    mul_nonneg hz hx.le,mul_nonneg (mul_nonneg hz hx.le) ht.le,hz,
    congrArg (· * T) h,congrArg (· * z) h]

lemma gap_right (d : Data x S y T) (hz : 0 ≤ z) (hu : z ≤ 1) :
    one x S (observe y T z) (T+z) = -(1+x)*(observe y T z-y) := by
  have hs := d.posS
  have ht := d.posT
  have hl : x*S/(S+1) ≤ observe y T z := by
    refine le_trans ?_ (d.hy.le.trans (d.obs_pos hz))
    rw [div_le_iff₀ (by positivity)]
    linarith only [d.hx]
  have hq : observe y T z * (T+z) = y*T+z := div_mul_cancel₀ _ (by positivity)
  have hc : x ≤ observe y T z * (T+z) / (T+z+1) := by
    rw [le_div_iff₀ (by positivity),hq,d.odds]
    linarith only [mul_nonneg hz (sub_nonneg.mpr d.xlt.le)]
  have hw : x ≤ (observe y T z * (T+z)+1) / (T+z+1) :=
    hc.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
  rw [one,max_eq_left (sub_nonneg.mpr (d.above hz hu)),max_eq_right (sub_nonpos.mpr hl),
    max_eq_left (sub_nonneg.mpr hw),max_eq_left (sub_nonneg.mpr hc),d.win]
  have eq (a b : ℝ) (h : 0 < b) :
      a*((a*b+1)/(b+1)-x)+(1-a)*(a*b/(b+1)-x) = a-x := by field_simp; ring
  rw [eq _ _ (by positivity)]
  apply mul_right_cancel₀ ht.ne'
  have r : (1+x)/T*T = 1+x := div_mul_cancel₀ _ ht.ne'
  linarith only [congrArg (· * x) r,d.odds,congrArg (· * x) d.odds]

lemma tie (d : Data x S y T) : one x S y T = 0 := by
  have h := d.gap_right le_rfl (show (0:ℝ) ≤ 1 from zero_le_one)
  have eq : observe y T 0 = y := by simpa [observe] using mul_div_cancel_right₀ y d.posT.ne'
  simpa only [eq,add_zero,sub_self,mul_zero] using h


lemma ch_pos (d : Data x S y T) (hz : 0 ≤ z) : 0 < change x S z :=
  add_pos_of_pos_of_nonneg d.hx
    (div_nonneg (mul_nonneg hz (sub_nonneg.mpr d.xlt.le)) d.posS.le)

lemma ch_lt (d : Data x S y T) (hu : z ≤ 1) : change x S z < 1 := by
  rw [change,add_comm,← lt_sub_iff_add_lt,div_lt_iff₀ d.posS,mul_comm z]
  exact mul_lt_mul_of_pos_left (hu.trans_lt d.hs) (sub_pos.mpr d.xlt)

lemma ch (d : Data x S y T) (z : ℝ) :
    (change x S z-x)*T = z*(1+x)*(1+1/S) := by
  have hs := d.posS
  rw [change,add_sub_cancel_left]
  field_simp
  linarith only [congrArg (· * z) d.mass]

lemma wide (d : Data x S y T) (w : 2*x ≤ z*(1-x)*(1+x)) :
    y ≤ change x S z*S/(S+1) := by
  have hs := d.posS
  have hx := d.hx
  have e : (y-x)*(S+1)*(1+x) = x*(1-x) := by
    calc
      _ = (y-x)*((1+x)*(S+1)) := by ring
      _ = x*(1-x) := by rw [← d.mass]; linear_combination (1-x) * d.diff
  rw [le_div_iff₀ (by positivity),change,add_mul,div_mul_cancel₀ _ hs.ne']
  apply le_of_mul_le_mul_right _ (show 0 < 1+x by positivity)
  linarith only [e,w]

lemma first_identity (d : Data x S y T) (w : 2*x ≤ z*(1-x)*(1+x)) :
    one (change x S z) S y T = change x S z - y -
      y*max ((y*T+1)/(T+1)-change x S z) 0 := by
  have hs := d.posS
  have hw := d.wide w
  have hh : y ≤ (change x S z*S+1)/(S+1) :=
    hw.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
  have hl : x ≤ change x S z := by
    have := (le_div_iff₀ (show 0 < S+1 by positivity)).mp hw
    apply d.hy.le.trans
    apply le_of_mul_le_mul_right _ hs
    linarith only [this,d.posY]
  rw [one,max_eq_left (sub_nonneg.mpr hh),max_eq_left (sub_nonneg.mpr hw),
    d.lose,max_eq_right (sub_nonpos.mpr hl),mul_zero,add_zero]
  congr 1
  field_simp
  ring

lemma first_bound (d : Data x S y T) (w : 2*x ≤ z*(1-x)*(1+x)) :
    one (change x S z) S y T * T ≤ (1+y)*z*(1+x)*(1+1/S)-2*x := by
  have ht := d.posT
  rw [d.first_identity w,d.win']
  have h := le_max_left (x+1/(T+1)-change x S z) (0:ℝ)
  have he : 1/(T+1)*(y*T) = x := by rw [d.odds]; field_simp
  linarith only [mul_le_mul_of_nonneg_right h (mul_pos d.posY ht).le,he,
    d.ch z,congrArg (· * y) (d.ch z),d.diff]

lemma second_bound (d : Data x S y T) (hz : 0 ≤ z) (hu : z ≤ 1) :
    y * one x S (observe y T z) (T+z) * T ≤ -x*(1+x)*z*(1-y) := by
  have ht := d.posT
  have hx := d.hx
  rw [d.gap_right hz hu]
  have e : x*(T+z) ≤ y*T := by
    rw [d.odds]
    exact mul_le_mul_of_nonneg_left (add_le_add_right hu _) hx.le
  have e' := mul_le_mul_of_nonneg_right e
    (mul_nonneg (show 0 ≤ 1+x by positivity) (sub_nonneg.mpr (d.obs_pos hz)))
  linarith only [e',congrArg (· * (x*(1+x))) (d.obs hz)]

lemma total (d : Data x S y T) (hz : 0 ≤ z) (hu : z ≤ 1)
    (w : 2*x ≤ z*(1-x)*(1+x)) :
    trial x S y T z * T ≤ x*(z*(1+x)*(2*y+(1+y)/S)-2*x) := by
  have h := mul_le_mul_of_nonneg_left (d.first_bound w) d.hx.le
  rw [trial,add_mul,div_eq_mul_one_div]
  linarith only [h,d.second_bound hz hu]

lemma full (d : Data x S y T) : 0 < trial x S y T 1 := by
  have hx := d.hx
  have hs := d.posS
  have ht := d.posT
  have w : 2*x ≤ 1*(1-x)*(1+x) := by
    nlinarith only [d.small,hx,mul_pos hx (sub_pos.mpr d.small)]
  have right : (y*T+1)/(T+1) ≤ change x S 1 := by
    rw [d.win',change,one_mul]
    refine add_le_add_right ((one_div_le_one_div_of_le ht
      (le_add_of_nonneg_right zero_le_one)).trans ?_) _
    rw [div_le_div_iff₀ ht hs]
    linarith only [d.mass,hx,mul_pos hx hs]
  have hh : y*(observe y T 1-y)*T = x*(1-y) := by
    calc
      _ = (observe y T 1-y)*(y*T) := by ring
      _ = x*(1-y) := by rw [d.odds]; linear_combination x * d.obs (z:=1) zero_le_one
  have id : trial x S y T 1 * T = x*(x*x+(1+x)*(y-x)+(1+x)*(1/S)) := by
    rw [trial,d.gap_right zero_le_one le_rfl,d.first_identity w,
      max_eq_right (sub_nonpos.mpr right),mul_zero,sub_zero]
    linarith only [congrArg (· * x) (d.ch 1),congrArg (· * x) d.diff,
      hh,congrArg (· * x) hh]
  apply pos_of_mul_pos_left _ ht.le
  rw [id]
  have := sub_pos.mpr d.hy
  positivity

lemma frac (d : Data x S y T) (hz : 0 < z) (hu : z < 1)
    (tiny : 4*x ≤ z*(1-z)) (big : 4 < x*(1-z)*S) : trial x S y T z < 0 := by
  have hx := d.hx
  have ht := d.posT
  have hs := d.posS
  have scale : z*(1+x) < 1 - (1-z)*3/4 := by
    linarith only [tiny,mul_lt_mul_of_pos_right hu hx,
      mul_lt_mul_of_pos_right hu (sub_pos.mpr hu)]
  have sc : z*(1+x) < 1 := by linarith only [scale,hu]
  have w : 2*x ≤ z*(1-x)*(1+x) := by
    have hr : 1/2 < (1-x)*(1+x) := by
      nlinarith only [d.small,hx,mul_pos hx (sub_pos.mpr d.small)]
    linarith only [mul_lt_mul_of_pos_left hr hz,tiny,mul_pos hz hz]
  have corr : 2*(y-x)+(1+y)/S < x*(1-z) := by
    apply lt_of_mul_lt_mul_right _ hs.le
    have h := mul_lt_mul_of_pos_left d.ht (sub_pos.mpr d.hy)
    rw [add_mul,div_mul_cancel₀ _ hs.ne']
    linarith only [d.diff,d.hy',d.xlt,big,h]
  have d1 := mul_lt_mul_of_pos_left scale hx
  have d2 := mul_lt_mul_of_pos_right sc
    (show 0 < 2*(y-x)+(1+y)/S by have := sub_pos.mpr d.hy;have := d.posY; positivity)
  have f : z*(1+x)*(2*y+(1+y)/S)-2*x < 0 := by
    linarith only [d1,d2,corr,mul_pos hx (sub_pos.mpr hu)]
  exact neg_of_mul_neg_left ((d.total hz.le hu.le w).trans_lt (mul_neg_of_pos_of_neg hx f)) ht.le

end Data

lemma witness (hz : 0 < z) (hu : z < 1) (bound : ℝ) :
    ∃ x S y T : ℝ, Data x S y T ∧ bound < S ∧ trial x S y T z < 0 := by
  let x := z*(1-z)/4
  have he : 4*x = z*(1-z) := by unfold x; ring
  have hx : 0 < x := by unfold x; have := sub_pos.mpr hu; positivity
  have sm : x < 1/4 := by linarith only [he,hu,mul_pos hz hz]
  have aa : 0 < 1-x := by linarith
  have ax : 0 < x*(1-z) := mul_pos hx (sub_pos.mpr hu)
  obtain ⟨S,hs⟩ := exists_gt (max (max bound 1) (4/(x*(1-z))))
  obtain ⟨lo,hi⟩ := max_lt_iff.mp hs
  obtain ⟨base,one⟩ := max_lt_iff.mp lo
  have big := (div_lt_iff₀ ax).mp hi
  let T := (1+x)*(S+1)/(1-x)
  have ht : S < T := by
    unfold T
    rw [lt_div_iff₀ aa]
    linarith only [hx,mul_pos hx (lt_trans one_pos one)]
  have tp := one.trans ht
  have hp := lt_trans one_pos tp
  let y := x*(T+1)/T
  have hy : x < y := by unfold y;rw [lt_div_iff₀ hp];linarith
  have yt : y < 1 := by
    unfold y
    rw [div_lt_one hp]
    linarith only [mul_lt_mul_of_pos_right sm hp,sm,tp]
  have d : Data x S y T :=
    ⟨hx,sm,one,ht,hy,yt,by unfold T; rw [mul_div_cancel₀ _ aa.ne'],div_mul_cancel₀ _ hp.ne'⟩
  exact ⟨x,S,y,T,d,base,d.frac hz hu he.le (by rw [mul_comm];exact big)⟩

/-- No fixed fractional step works uniformly. The full step is
strictly positive for the same pair. The first mass may be arbitrarily large. -/
theorem every_fraction (hz : 0 < z) (hu : z < 1) (bound : ℝ) :
    ∃ x S y T : ℝ, 0 < x ∧ x < y ∧ y < 1 ∧ bound < S ∧ 1 < S ∧ S < T ∧
      0 < change x S z ∧ change x S z < 1 ∧ 0 < observe y T z ∧ observe y T z < 1 ∧
      one x S y T = 0 ∧ trial x S y T z < 0 ∧ 0 < trial x S y T 1 := by
  obtain ⟨x,S,y,T,d,hs,hf⟩ := witness hz hu bound
  exact ⟨x,S,y,T,d.hx,d.hy,d.hy',hs,d.hs,d.ht,d.ch_pos hz.le,d.ch_lt hu.le,
    d.posY.trans_le (d.obs_pos hz.le),d.obs_lt hz.le,d.tie,hf,d.full⟩

open Filter Topology

lemma Data.tight {U : ℝ} (d : Data x S y T) (hu : T < U) :
    x < y*U/(U+1) := by
  have hp := d.posT.trans hu
  rw [lt_div_iff₀ (by positivity)]
  linarith only [mul_lt_mul_of_pos_left hu (sub_pos.mpr d.hy), d.odds]

lemma Data.tied_above {U : ℝ} (d : Data x S y T) (hu : T < U) :
    one x S y U = 0 := by
  have hu' := d.posT.trans hu
  have ht := d.posT
  have aux (t : ℝ) (hp : 0 < t) (h : x ≤ y*t/(t+1)) :
      one x S y t =
      x*max ((x*S+1)/(S+1)-y) 0 + (1-x)*max (x*S/(S+1)-y) 0 - (y-x) := by
    have hh : x ≤ (y*t+1)/(t+1) :=
      h.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
    rw [one,max_eq_left (sub_nonneg.mpr hh),max_eq_left (sub_nonneg.mpr h)]
    congr 1
    field_simp
    ring
  rw [aux U hu' (d.tight hu).le,← aux T ht d.lose.symm.le,d.tie]

lemma continuous_trial (ht : 0 < T) (hz : 0 ≤ z) (x y : ℝ) :
    ContinuousAt (fun m => trial x S y m z) T := by
  unfold trial one observe change
  fun_prop (disch := positivity)

lemma Data.right_open (d : Data x S y T) (hz : 0 < z)
    (hf : trial x S y T z < 0) :
    ∃ U : ℝ, T < U ∧ one x S y U = 0 ∧ x < y*U/(U+1) ∧
        trial x S y U z < 0 ∧ 0 < trial x S y U 1 := by
  have e : ∀ᶠ u in 𝓝 T, trial x S y u z < 0 :=
    (continuous_trial (S := S) d.posT hz.le x y).eventually (gt_mem_nhds hf)
  have f : ∀ᶠ u in 𝓝 T, 0 < trial x S y u 1 :=
    (continuous_trial (S := S) d.posT zero_le_one x y).eventually (lt_mem_nhds d.full)
  have g : ∀ᶠ u in 𝓝[>] T, T < u := self_mem_nhdsWithin
  obtain ⟨U,hu,hz',ho⟩ := (g.and ((e.and f).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨U,hu,d.tied_above hu,d.tight hu,hz',ho⟩

lemma realize (hx : 0 < x) (hu : x < 1) (hs : 0 < S) :
    ∃ A : Arm, p A = x ∧ s A = S := by
  let A : Arm := ⟨x*S,(1-x)*S,mul_pos hx hs,mul_pos (sub_pos.mpr hu) hs⟩
  have h : s A = S := by unfold s A; dsimp; ring
  refine ⟨A,?_,h⟩
  rw [p,h]
  exact mul_div_cancel_right₀ _ hs.ne'

/-- All six arms are genuine positive beta priors. At the initial
indifference, each of the four possible one-observation continuations
has a unique optimal action. -/
theorem every_fraction_arms (hz : 0 < z) (hu : z < 1) (bound : ℝ) :
    ∃ A B C E H : Arm,
      bound < s A ∧ 1 < s A ∧ s A < s B ∧ p A < p B ∧
      p A < p (D B) ∧ p B < p (W A) ∧
      p C = change (p A) (s A) z ∧ s C = s A ∧
      p E = observe (p B) (s B) z ∧ s E = s B+z ∧
      p H = change (p A) (s A) 1 ∧ s H = s A ∧
      G 1 A B = 0 ∧
      p A * G 1 C B + p B * G 1 A E < 0 ∧
      0 < p A * G 1 H B + p B * G 1 A (W B) := by
  obtain ⟨x,S,y,T,d,hs,hf⟩ := witness hz hu bound
  obtain ⟨U,hu',tie,tight,short,full⟩ := d.right_open hz hf
  have hp := d.posT.trans hu'
  have eh : 0 < observe y U z :=
    div_pos (add_pos (mul_pos d.posY hp) hz) (add_pos hp hz)
  have et : observe y U z < 1 := by
    rw [observe,div_lt_one (add_pos hp hz)]
    simpa only [one_mul] using add_lt_add_left (mul_lt_mul_of_pos_right d.hy' hp) z
  obtain ⟨A,ax,as'⟩ := realize d.hx d.xlt d.posS
  obtain ⟨B,by',bt⟩ := realize d.posY d.hy' hp
  obtain ⟨C,cx,cs⟩ := realize (d.ch_pos hz.le) (d.ch_lt hu.le) d.posS
  obtain ⟨E,ey,es⟩ := realize eh et (add_pos hp hz)
  obtain ⟨H,hx,hss⟩ := realize (d.ch_pos zero_le_one) (d.ch_lt le_rfl) d.posS
  have win : y < (x*S+1)/(S+1) := by
    rw [d.win,add_comm,← sub_lt_iff_lt_add,lt_div_iff₀ d.posT,d.diff]
    linarith
  have a : A.a = x*S := by rw [← ps A,ax,as']
  have b : B.a = y*U := by rw [← ps B,by',bt]
  refine ⟨A,B,C,E,H,?_⟩
  simp only [one_eq,pD,pW,sW,a,b,ax,as',by',bt,cx,cs,ey,es,hx,hss]
  exact ⟨hs,d.hs,d.ht.trans hu',d.hy,tight,win,trivial,trivial,trivial,trivial,trivial,trivial,tie,short,full⟩

end
end BerryUniform.Fractional
