import NR53.TierScale
import NR53.SoloRun
import NR53.PaidWhile

/-! The O cutoff with a threshold measured in the common row bound m. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.Route
open Finset
variable {F : Type} [Field F] [DecidableEq F] {r m N k L : ℕ} {x : Input F} {u : Answer}
  {δ : ℝ} {I : Type*}

theorem upper_bound (h : 0 < δ) (v : Valid (x,u)) (p : 0 < x.rows)
    (a : x.rows ≤ m) (b : spanSize x ≤ N) (c : (L:ℝ) ≤ k*(m:ℝ)^((2:ℝ)/3)) :
    billLoop (oneRate (2+δ)) (fast F) x u L ≤
      ((14000*(2+k):ℕ):ℝ) * upperTime δ m N := by
  obtain ⟨z,d,e,j⟩ := proportional p a c
  have l := fast_charge F h
  obtain ⟨q,t,w,g⟩ := l.pays v p L
  have f := w.tour.limits (c := 1) p d e
  norm_num at f
  apply g.trans (mul_le_mul_of_nonneg_right f (zero_le_one.trans (l.one p)) |>.trans _)
  have r := quota h.le p a b
  have n : 0 ≤ multiplier δ m N := (Nat.cast_nonneg _).trans (multiplier_ge (p.trans_le a) h.le N)
  calc
    _ = 70*(z:ℝ)*(logFactor x.rows * oneRate (2+δ) x) := by ring
    _ ≤ 70*(z:ℝ)*(25*x.rows * multiplier δ m N) := by gcongr
    _ = 1750*((z:ℝ)*x.rows)*multiplier δ m N := by ring
    _ ≤ 1750*(8*(2+(k:ℝ))*(m:ℝ)^((4:ℝ)/3))*multiplier δ m N := by gcongr
    _ = _ := by unfold upperTime;push_cast;ring

theorem upper_paid (h : 0 < δ) (x : I → Input F) (u : I → Answer) (L m N : I → ℕ)
    (v : ∀ i, Valid (x i,u i)) (p : ∀ i, 0 < (x i).rows)
    (a : ∀ i, (x i).rows ≤ m i) (b : ∀ i, spanSize (x i) ≤ N i)
    (c : ∀ i, (L i:ℝ) ≤ k*(m i:ℝ)^((2:ℝ)/3)) :
    Paid F (fun i => (entry (x i,u i),L i)) (fun i => stop (x i) (u i) (L i))
      (fun i => upperTime δ (m i) (N i)) :=
  ((fast_charge F h).paid_loop x u L v p).grow (14000*(2+k))
    (fun i => upper_bound h (v i) (p i) (a i) (b i) (c i))

/-! Single searches with no update after the crossing augmentation. -/
theorem distance_term (p : 0 < r) (a : r ≤ m)
    (b : (L:ℝ) ≤ k*(m:ℝ)^((2:ℝ)/3)) :
    (L:ℝ) / Real.sqrt r * r ≤ k*(m:ℝ)^((7:ℝ)/6) := by
  have mp := p.trans_le a
  calc
    _ = (L:ℝ)*Real.sqrt r := by
      rw [div_mul_eq_mul_div,div_eq_iff (by positivity),mul_assoc,Real.mul_self_sqrt (by positivity)]
    _ ≤ (k*(m:ℝ)^((2:ℝ)/3)) * Real.sqrt m := by gcongr
    _ = _ := by
      rw [Real.sqrt_eq_rpow,mul_assoc,← Real.rpow_add (by positivity)]
      ring_nf

theorem middle_bound (h : 0 < δ) (p : 0 < x.rows)
    (a : x.rows ≤ m) (b : spanSize x ≤ N) (c : (L:ℝ) ≤ k*(m:ℝ)^((2:ℝ)/3)) :
    singleTime (2+δ) x u L ≤
      ((100+300*k:ℕ):ℝ) * middleTime δ m N (additions x u (follow x u L)) := by
  let g := additions x u (follow x u L)
  let P := multiplier δ m N
  have f := fast_charge F h
  have j := quota h.le p a b
  have pos : 0 ≤ oneRate (2+δ) x := zero_le_one.trans (f.one p)
  have l : 1 ≤ (logFactor x.rows:ℝ) := by exact_mod_cast logFactor_pos _
  have r := (le_mul_of_one_le_left pos l).trans j
  have e : 0 ≤ P := (Nat.cast_nonneg _).trans (multiplier_ge (p.trans_le a) h.le N)
  have mp := p.trans_le a
  have w : (m:ℝ) ≤ (m:ℝ)^((7:ℝ)/6) := by
    simpa using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ (m:ℝ) by exact_mod_cast mp)
      (by norm_num : (1:ℝ) ≤ 7/6)
  have t := distance_term p a c
  have y : (x.rows:ℝ) ≤ m := Nat.cast_le.mpr a
  calc
    _ = (4+2*(g:ℝ))*oneRate (2+δ) x + 12*((L:ℝ)/Real.sqrt x.rows) *
          (logFactor x.rows * oneRate (2+δ) x) := by
      unfold singleTime singleBill g;ring
    _ ≤ (4+2*(g:ℝ))*(25*x.rows*P) + 12*((L:ℝ)/Real.sqrt x.rows) * (25*x.rows*P) := by gcongr
    _ = (100*x.rows + 50*g*(x.rows:ℝ)+300*((L:ℝ)/Real.sqrt x.rows*x.rows))*P := by ring
    _ ≤ (100*(m:ℝ)^((7:ℝ)/6) + 50*g*(m:ℝ)+300*(k*(m:ℝ)^((7:ℝ)/6)))*P := by
      have q := y.trans w
      gcongr
    _ ≤ (100+300*(k:ℝ))*(((m:ℝ)^((7:ℝ)/6)+g*(m:ℝ))*P) := by
      have t₁ : (50:ℝ)*g*m*P ≥ 0 := by positivity
      have t₂ : (300:ℝ)*k*g*m*P ≥ 0 := by positivity
      linarith
    _ = _ := by unfold middleTime;push_cast;rfl

theorem middle_paid (h : 0 < δ) (x : I → Input F) (u : I → Answer) (L m N : I → ℕ)
    (v : ∀ i, Valid (x i,u i)) (p : ∀ i, 0 < (x i).rows)
    (a : ∀ i, (x i).rows ≤ m i) (b : ∀ i, spanSize (x i) ≤ N i)
    (c : ∀ i, (L i:ℝ) ≤ k*(m i:ℝ)^((2:ℝ)/3)) :
    Paid F (fun i => (entry (x i,u i),L i)) (fun i => follow (x i) (u i) (L i))
      (fun i => middleTime δ (m i) (N i) (additions (x i) (u i) (follow (x i) (u i) (L i)))) :=
  (paid_follow h x u L v p).grow (100+300*k)
    (fun i => middle_bound h (p i) (a i) (b i) (c i))

/-! Untruncated one-at-a-time algorithm for the lower tier. The answer is produced by the same shortest-search oracle as in O. -/
namespace Bottom

def test (a : Entry F) := (HI.first F).run a.val
def success (a : Entry F) := decide ((test a).1 ≤ a.val.1.rows)
def left (a : Entry F) := a.val.1.rows - (pairsAt a.val.1 a.val.2).card

theorem report (a : Entry F) : Len.Report a.val a.val.1.rows (test a) :=
  (HI.first F).ok a.val a.property.1 a.property.2

theorem hit (a : Entry F) (h : success a) :
    Len.Gain a.val (test a).1 (test a).2 :=
  (report a).hit (of_decide_eq_true h)

def advance (a : Entry F) (h : success a) : Entry F :=
  ⟨(a.val.1,(test a).2),(hit a h).1.1,a.property.2⟩

theorem count (a : Entry F) (h : success a) :
    (pairsAt a.val.1 (test a).2).card = (pairsAt a.val.1 a.val.2).card+1 :=
  (hit a h).1.gain a.property.1

theorem less (a : Entry F) (h : success a) : left (advance a h) < left a := by
  have z : 2*(pairsAt a.val.1 (test a).2).card + (unitsAt a.val.1 (test a).2).card =
      a.val.1.rows := (hit a h).1.1.2
  have := count a h
  change a.val.1.rows - (pairsAt a.val.1 (test a).2).card < left a
  unfold left
  omega

def run (a : Entry F) : Answer :=
  if h : success a then run (advance a h) else a.val.2
termination_by left a
decreasing_by apply less

theorem correct (a : Entry F) : Exit a.val.1 a.val.2 a.val.1.rows (run a) := by
  rw [run]
  split
  · rename_i h
    have v := correct (advance a h)
    change Exit a.val.1 (test a).2 a.val.1.rows _ at v
    have e := (count a h).symm
    have z := v.gain
    refine ⟨v.valid,v.units.trans (hit a h).1.2.1,Or.inl v.best,by omega,?_⟩
    intro eq
    omega
  · rename_i h
    have e := (report a).complete a.property.1 le_rfl
      (lt_of_not_ge (fun q => h (decide_eq_true q)))
    exact ⟨a.property.1,Subset.rfl,Or.inl e,le_rfl,fun _ => rfl⟩
termination_by left a
decreasing_by apply less

def gain (a : Entry F) := additions a.val.1 a.val.2 (run a)

theorem gain_step (a : Entry F) (h : success a) : gain a = gain (advance a h)+1 := by
  have v := (correct (advance a h)).gain
  change (pairsAt a.val.1 (test a).2).card ≤ (pairsAt a.val.1 (run (advance a h))).card at v
  have e := count a h
  unfold gain additions
  rw [run,dite_eq_left h]
  change _ = (pairsAt a.val.1 (run (advance a h))).card - (pairsAt a.val.1 (test a).2).card + 1
  omega

/-! Lower tier. Count all successful searches and one final test. Even a complete reconstruction of coordinates at each test fits the bound. -/
def fee (δ : ℝ) (a : Entry F) :=
  Charged.fixedCost (2+δ) a.val.1 + oneRate (2+δ) a.val.1

def total (δ : ℝ) (a : Entry F) := (gain a+1:ℝ)*fee δ a

theorem paid_test (h : 0 < δ) :
    Paid F (fun a : Entry F => a.val) test (fee δ) := by
  let x := fun a : Entry F => a.val
  have z := fast_charge F h
  have e : Dense F (2+δ+1/4) (fun a => (x a).1.rows) (fun a => spanSize (x a).1) :=
    ⟨z.square,by linarith,fun i => i.property.2,fun _ => Nat.le_add_right _ _⟩
  have g : Paid F x (fun a => entry (x a)) (fee δ) :=
    Paid.input.pair ((paid_coords x e).mono fun i =>
      le_add_of_nonneg_right (zero_le_one.trans (z.one i.property.2)))
  exact g.seq ((HI.paid_first x (fun i => i.property.1) (fun i => i.property.2)).mono
    (fun i => (le_add_of_nonneg_left (by unfold Greedy.rate wideTime;positivity :
      0 ≤ Greedy.rate (2+δ) (x i).1)).trans
      (le_add_of_nonneg_left (by unfold Charged.fixedCost wideTime;positivity))))

theorem paid (h : 0 < δ) :
    Paid F (fun a : Entry F => a.val) run (total δ) := by
  have b : Budget (fee (F := F) δ) := by
    intro a
    exact ((fast_charge F h).one a.property.2).trans
      (le_add_of_nonneg_left (by unfold Charged.fixedCost wideTime;positivity))
  have q (a : Entry F) : fee δ a ≤ total δ a :=
    le_mul_of_one_le_left (zero_le_one.trans (b a)) (by simp)
  have g := paid_test (F := F) h
  have e : Paid F (fun a : Entry F => a.val) success (fee δ) :=
    (g.pair Paid.input).thenFixed (Fixed.var.fst.fst.atMost Fixed.var.snd.fst.fst.fst) b
  let v := fun a : Entry F => (a.val.1,run a)
  have t : Paid F (fun a : Entry F => a.val) v (total δ) := by
    refine Paid.runWhile (n := fun a => a.val.1.rows) left (fun _ => Nat.sub_le _ _) b q ?_
      Paid.input.fst.fst.fst e (fun j => (advance j.val j.property).val) ?_
      ((Paid.input.fst.pair g.snd).pull Subtype.val)
    · intro i hi
      unfold v
      rw [run,dite_eq_right (by simp [hi])]
    · intro j
      refine ⟨advance j.val j.property,less _ _,?_,rfl,?_⟩
      · unfold v
        rw [run,dite_eq_left j.property]
        rfl
      · unfold total
        rw [gain_step j.val j.property]
        have eq : fee δ (advance j.val j.property) = fee δ j.val := rfl
        rw [eq,Nat.cast_add,Nat.cast_one]
        exact le_of_eq (by ring)
  exact t.snd

theorem fee_bound (h : 0 < δ) (a : Entry F) :
    fee δ a ≤ 26*timeAt (5/4+δ) a.val.1 := by
  let x := a.val.1
  have p : 0 < x.rows := a.property.2
  have l : 1 ≤ (logFactor x.rows:ℝ) := by exact_mod_cast logFactor_pos _
  have t := full_cover h.le p (α := 1/4) le_rfl 1 (by norm_num)
  have v : (1:ℝ) ≤ 1*(x.rows:ℝ)^((1:ℝ)/4)*logFactor x.rows :=
    by
      rw [one_mul]
      exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by exact_mod_cast p) (by norm_num)) l
  norm_num at t
  unfold fee
  refine le_trans (add_le_add le_rfl (le_mul_of_one_le_left
    (zero_le_one.trans ((fast_charge F h).one p)) v)) ?_
  rw [one_mul]
  exact t

end Bottom

/-! W.7. Bounds in terms of the common caps on the rows and total axes. -/
section

def lowerTime (δ : ℝ) (m N g : ℕ) :=
  (g+1:ℝ) * (m:ℝ)^((5:ℝ)/4) * multiplier δ m N

omit [Field F] [DecidableEq F] in
theorem inflate (h : 0 ≤ δ) (p : 0 < x.rows) (a : x.rows ≤ m) (b : spanSize x ≤ N)
    {g : ℝ} (u : 0 ≤ g) :
    timeAt (g+δ) x ≤ (m:ℝ)^g * multiplier δ m N := by
  have t := p.trans_le a
  have l := logFactor_mono b
  calc
    _ ≤ (m:ℝ)^(g+δ)*N*(logFactor N:ℝ)^2 := by unfold timeAt;gcongr
    _ = _ := by unfold multiplier;rw [Real.rpow_add (by positivity)];ring

omit [Field F] [DecidableEq F] in
theorem room (h : 0 ≤ δ) (p : 0 < x.rows) (a : x.rows ≤ m) (b : spanSize x ≤ N)
    {g : ℝ} (u : 1 ≤ g) :
    (x.rows:ℝ)*spanSize x ≤ (m:ℝ)^g * multiplier δ m N :=
  (product_cover _ (by linarith) p).trans (inflate h p a b (by linarith))

theorem bottom_paid (h : 0 < δ) (e : I → Entry F) (m N : I → ℕ)
    (a : ∀ i, (e i).val.1.rows ≤ m i) (b : ∀ i, spanSize (e i).val.1 ≤ N i) :
    Paid F (fun i => (e i).val) (fun i => Bottom.run (e i))
      (fun i => lowerTime δ (m i) (N i) (Bottom.gain (e i))) := by
  apply ((Bottom.paid h).pull e).grow 26
  intro i
  let y := e i
  have t := (Bottom.fee_bound h y).trans (mul_le_mul_of_nonneg_left
    (inflate h.le y.property.2 (a i) (b i) (by norm_num : (0:ℝ) ≤ 5/4)) (by norm_num))
  apply (mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ (Bottom.gain y:ℝ)+1)).trans
  unfold lowerTime y
  push_cast
  exact le_of_eq (by ring)

omit [Field F] [DecidableEq F] in
theorem lower_room (h : 0 ≤ δ) (p : 0 < x.rows) (a : x.rows ≤ m) (b : spanSize x ≤ N)
    (g : ℕ) : (x.rows:ℝ)*spanSize x ≤ lowerTime δ m N g := by
  have w := room h p a b (by norm_num : (1:ℝ) ≤ 5/4)
  rw [lowerTime,mul_assoc]
  exact w.trans (le_mul_of_one_le_left (le_trans (by positivity) w) (by simp))

omit [Field F] [DecidableEq F] in
theorem middle_room (h : 0 ≤ δ) (p : 0 < x.rows) (a : x.rows ≤ m) (b : spanSize x ≤ N)
    (g : ℕ) : (x.rows:ℝ)*spanSize x ≤ middleTime δ m N g := by
  have w := room h p a b (by norm_num : (1:ℝ) ≤ 7/6)
  have u := multiplier_ge (p.trans_le a) h N
  rw [middleTime,add_mul]
  exact w.trans (le_add_of_nonneg_right
    (mul_nonneg (by positivity) ((Nat.cast_nonneg _).trans u)))

end

end NR53.Ordinary.Route
