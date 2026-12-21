import WLMI.Pairs.Radix
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Sparse metric balls for approximate fitting of differences

An edge has a blue (tail) and red (head) endpoint. Both directions can
be traversed at the same auxiliary length. Paths are stored as lists of
edge indices, with common tails shared.
-/
noncomputable section
namespace WLMI.Ball
open Finset Function
variable {n m : ℕ}

abbrev Graph (m n : ℕ) := Fin n → Fin m × Fin m
abbrev Path (n : ℕ) := List (Fin n)
abbrev Mark (m n : ℕ) := Fin m × ℝ × ℝ × Path n
abbrev Labels (m n : ℕ) := Fin m → Option (Mark m n)
abbrev Root (m : ℕ) := Option (Fin m)

def gap (G : Graph m n) (w : Wt n) (x : Wt m) (e : Fin n) :=
  w e - (x (G e).2 - x (G e).1)

def total (u : Wt n) (p : Path n) := (p.map u).sum

/-- A path certificate. The last inequality telescopes along the path,
including when it is traversed in the reverse direction. -/
structure Route (G : Graph m n) (w u : Wt n) (i : Fin m) (z : Mark m n) : Prop where
  dist : total u z.2.2.2 = z.2.1
  signed : |z.2.2.1| ≤ total (fun e => |w e|) z.2.2.2
  test : ∀ x : Wt m, |z.2.2.1-(x i - x z.1)| ≤ total (fun e => |gap G w x e|) z.2.2.2

def blank (n : ℕ) (i : Fin m) : Mark m n := (i,0,0,[])

def extend (z : Mark m n) (e : Fin n) (d c : ℝ) : Mark m n :=
  (z.1,z.2.1+d,z.2.2.1+c,e::z.2.2.2)

variable {G : Graph m n} {w u : Wt n} {z a b : Mark m n} {i j : Fin m}
  {e : Fin n} {f : Labels m n} {r : Root m} {c d R h : ℝ}

@[simp] theorem total_empty (u : Wt n) : total u [] = 0 := rfl
@[simp] theorem total_cons (u : Wt n) (e : Fin n) (l : Path n) :
    total u (e::l) = u e + total u l := rfl

theorem total_le {l : Path n} (hu : ∀ e ∈ l, u e ≤ c) :
    total u l ≤ l.length*c := by
  induction l with
  | nil => simp
  | cons e l ih =>
    have hh := ih fun i hi => hu i (by simp [hi])
    rw [total_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith [hu e (by simp)]

theorem blank_ok (G : Graph m n) (w u : Wt n) (i : Fin m) :
    Route G w u i (blank n i) := by
  refine ⟨rfl,?_,fun x => ?_⟩ <;> simp [blank]

theorem Route.extend (hz : Route G w u i z) (e : Fin n) (hc : |c| = |w e|)
    (hv : ∀ x : Wt m, |c - (x j - x i)| = |gap G w x e|) :
    Route G w u j (Ball.extend z e (u e) c) := by
  refine ⟨?_,?_,fun x => ?_⟩
  · simp [Ball.extend,hz.dist,add_comm]
  · simp only [Ball.extend,total_cons]
    linarith [abs_add_le z.2.2.1 c,hz.signed]
  · simp only [Ball.extend,total_cons]
    rw [show z.2.2.1+c-(x j-x z.1) = (c-(x j-x i))+(z.2.2.1-(x i-x z.1)) by ring,
      ← hv x]
    exact (abs_add_le ..).trans (add_le_add le_rfl (hz.test x))

theorem Route.forward (hz : Route G w u (G e).1 z) :
    Route G w u (G e).2 (Ball.extend z e (u e) (w e)) :=
  hz.extend e rfl (fun _ => rfl)

theorem Route.backward (hz : Route G w u (G e).2 z) :
    Route G w u (G e).1 (Ball.extend z e (u e) (-w e)) := by
  apply hz.extend e (abs_neg _)
  intro x
  rw [← abs_neg (gap ..)]
  congr 1; unfold gap; ring

/-- Number of vertices already assigned to a ball. -/
def count (f : Labels m n) := (univ.filter fun i => (f i).isSome).card

def occupied (f : Labels m n) (i : Fin m) := (f i).isSome = true

theorem count_le (f : Labels m n) : count f ≤ m :=
  (card_le_univ _).trans_eq (Fintype.card_fin _)

theorem count_inc (z : Mark m n) (hi : f i = none) :
    count f + 1 ≤ count (update f i (some z)) := by
  apply card_lt_card
  refine ⟨fun j hj => ?_,fun hh => ?_⟩
  · by_cases h : j = i
    · simp [h]
    · simpa [h] using hj
  · have h' := hh (show i ∈ univ.filter fun j => (update f i (some z) j).isSome by simp)
    simp [hi] at h'

structure Forest (G : Graph m n) (w u : Wt n) (h : ℝ) (f : Labels m n) : Prop where
  root : ∀ ⦃i z⦄, f i = some z → occupied f z.1
  reach : ∀ ⦃i z⦄, f i = some z → Route G w u i z
  bound : ∀ ⦃i z⦄, f i = some z → z.2.1 ≤ h
  length : ∀ ⦃i z⦄, f i = some z → z.2.2.2.length < count f

theorem Forest.grow (hf : Forest G w u h f) (hi : f i = none)
    (hr : occupied f z.1 ∨ z.1 = i) (hp : Route G w u i z)
    (hh : z.2.1 ≤ h) (hl : z.2.2.2.length ≤ count f) :
    Forest G w u h (update f i (some z)) := by
  have ht : ∀ j, occupied f j → occupied (update f i (some z)) j := by
    intro j hj; by_cases he : j = i <;> simp [occupied,he] at hj ⊢
    exact hj
  have hn := count_inc z hi
  constructor <;> intro j a ha <;> by_cases he : j = i
  all_goals try
    subst j; rw [update_self,Option.some.injEq] at ha; subst a
  all_goals try rw [update_of_ne he] at ha
  · rcases hr with hr|hr
    · exact ht _ hr
    · simp [occupied,hr]
  · exact ht _ (hf.root ha)
  · exact hp
  · exact hf.reach ha
  · exact hh
  · exact hf.bound ha
  · omega
  · have := hf.length ha; omega

end WLMI.Ball
end

/-!
# One frontier event per undirected edge

An edge is charged its unused length times the rate. Once its endpoints
are separated, the charge becomes one. These charges allow us to account
for all the cuts using just one inequality.
-/
noncomputable section
namespace WLMI.Ball
open Finset Function
variable {m n : ℕ}

abbrev Event (m n : ℕ) := Fin m × Mark m n
abbrev Seat (m n : ℕ) := Option (Mark m n)
abbrev Appointment (m n : ℕ) := Cand (Event m n)

def announce (i : Fin m) (a : Mark m n) : Appointment m n := some (price a.2.1,i,a)

def ticket (r : Root m) (e : Fin n) (d w : ℝ) (i j : Fin m) (x y : Seat m n) :
    Appointment m n :=
  match x,y with
  | some a, none => if r = some a.1 then announce j (extend a e d w) else none
  | none, some b => if r = some b.1 then announce i (extend b e d (-w)) else none
  | _,_ => none

def ticketFee (r : Root m) (R t d : ℝ) (x y : Seat m n) :=
  match x,y with
  | none,none => R*d
  | some a, none => if r = some a.1 then R*(a.2.1+d-t) else 1
  | none, some b => if r = some b.1 then R*(b.2.1+d-t) else 1
  | some a, some b => if a.1 = b.1 then 0 else 1

def amount {X : Type} (x : Option X) : ℝ := if x.isSome then 1 else 0

def late {X : Type} (t : ℝ) (x : Cand X) := ∀ z, x = some z → t ≤ real z.1

def events (G : Graph m n) (w u : Wt n) (r : Root m) (f : Labels m n) (e : Fin n) :=
  ticket r e (u e) (w e) (G e).1 (G e).2 (f (G e).1) (f (G e).2)

def charge (G : Graph m n) (u : Wt n) (r : Root m) (f : Labels m n) (R t : ℝ) (e : Fin n) :=
  ticketFee r R t (u e) (f (G e).1) (f (G e).2)

def fees (G : Graph m n) (u : Wt n) (r : Root m) (f : Labels m n) (R t : ℝ) :=
  ∑ e, charge G u r f R t e

def width (G : Graph m n) (w u : Wt n) (r : Root m) (f : Labels m n) :=
  ∑ e, amount (events G w u r f e)

def Future (G : Graph m n) (w u : Wt n) (r : Root m) (f : Labels m n) (t : ℝ) :=
  ∀ e, late t (events G w u r f e)

variable {G : Graph m n} {w u : Wt n} {z a b : Mark m n} {i j : Fin m}
  {e : Fin n} {f : Labels m n} {r : Root m} {R h t t' d v : ℝ}
  {x y : Seat m n}

@[simp] theorem late_none {X : Type} (t : ℝ) : late t (none : Cand X) := fun _ h => nomatch h

@[simp] theorem late_announce (i : Fin m) (a : Mark m n) (t : ℝ) :
    late t (announce i a) ↔ t ≤ a.2.1 := by simp [late,announce]

@[simp] theorem quiet (G : Graph m n) (w u : Wt n) (f : Labels m n) (e) :
    events G w u none f e = none := by
  unfold events ticket
  split <;> simp

@[simp] theorem amount_none {X : Type} : amount (none : Option X) = 0 := rfl
@[simp] theorem amount_some {X : Type} (x : X) : amount (some x) = 1 := rfl

theorem width_nonneg (G : Graph m n) (w u : Wt n) (r : Root m) (f : Labels m n) :
    0 ≤ width G w u r f := sum_nonneg fun _ _ => by unfold amount; split <;> norm_num

theorem ticket_nonneg (hr : 0 ≤ R) (hd : 0 ≤ d) (ht : late t (ticket r e d v i j x y)) :
    0 ≤ ticketFee r R t d x y := by
  cases x <;> cases y <;> simp only [ticket,ticketFee] at ht ⊢
  · exact mul_nonneg hr hd
  · split at ht <;> simp only [*,ite_true,ite_false,late_announce,extend] at ht ⊢
    · exact mul_nonneg hr (sub_nonneg.mpr ht)
    · norm_num
  · split at ht <;> simp only [*,ite_true,ite_false,late_announce,extend] at ht ⊢
    · exact mul_nonneg hr (sub_nonneg.mpr ht)
    · norm_num
  · split <;> norm_num

theorem fees_nonneg (hr : 0 ≤ R) (hu : ∀ i, 0 ≤ u i) (ht : Future G w u r f t) :
    0 ≤ fees G u r f R t := sum_nonneg fun i _ => ticket_nonneg hr (hu i) (ht i)

theorem ticket_elapsed (r : Root m) (R t t' d v : ℝ) (x y : Seat m n)
    (e : Fin n) (i j : Fin m) :
    ticketFee r R t' d x y + R * (t'-t) * amount (ticket r e d v i j x y) =
      ticketFee r R t d x y := by
  cases x <;> cases y <;> simp only [ticket,ticketFee]
  all_goals first | split <;> simp [announce] <;> ring | simp

theorem elapsed (G : Graph m n) (w u : Wt n) (r : Root m) (f : Labels m n) (R t t' : ℝ) :
    fees G u r f R t' + R*(t'-t)*width G w u r f = fees G u r f R t := by
  rw [fees,fees,width,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun e _ => ticket_elapsed ..

theorem ticket_close (hr : 0 ≤ R) (hd : 0 ≤ d) (ht : late t (ticket r e d v i j x y)) :
    ticketFee none R 0 d x y ≤ ticketFee r R t d x y + amount (ticket r e d v i j x y) := by
  have hn := ticket_nonneg hr hd ht
  cases x <;> cases y <;> simp only [ticket,ticketFee] at hn ⊢
  all_goals try simp
  all_goals split <;> simp_all [announce]

theorem close (hr : 0 ≤ R) (hu : ∀ i, 0 ≤ u i) (ht : Future G w u r f t) :
    fees G u none f R 0 ≤ fees G u r f R t + width G w u r f := by
  rw [fees,fees,width,← sum_add_distrib]
  exact sum_le_sum fun e _ => ticket_close hr (hu e) (ht e)

theorem ticket_edit (hz : r = some z.1) (hd : t = z.2.1)
    (hr : 0 ≤ R) (h : late t (ticket r e d v i j none y)) :
    ticketFee r R t d (some z) y ≤ ticketFee r R t d none y := by
  cases y with
  | none => simp [ticketFee,hz,hd]
  | some b =>
    by_cases he : z.1 = b.1
    · simp [ticket,hz,he,extend] at h
      simp [ticketFee,hz,he]
      exact mul_nonneg hr (sub_nonneg.mpr h)
    · simp [ticketFee,hz,he]

theorem ticket_reverse (r : Root m) (R t d : ℝ) (x y : Seat m n) :
    ticketFee r R t d x y = ticketFee r R t d y x := by
  cases x <;> cases y <;> simp [ticketFee,eq_comm]

theorem late_reverse : late t (ticket r e d v i j x y) ↔ late t (ticket r e d (-v) j i y x) := by
  cases x <;> cases y <;> simp [ticket]

theorem edited (hz : r = some z.1) (hd : t = z.2.1) (hr : 0 ≤ R)
    (hi : f i = none) (hu : ∀ j, 0 ≤ u j) (ht : Future G w u r f t) :
    fees G u r (update f i (some z)) R t ≤ fees G u r f R t ∧
      Future G w u r (update f i (some z)) t := by
  have ha (e : Fin n) : charge G u r (update f i (some z)) R t e ≤ charge G u r f R t e ∧
      late t (events G w u r (update f i (some z)) e) := by
    have hh := ht e
    unfold events at hh
    unfold charge events
    by_cases hx : (G e).1 = i
    · by_cases hy : (G e).2 = i
      · simp [hx,hy,hi,ticketFee,ticket,mul_nonneg hr (hu e)]
      · rw [hx,update_self,update_of_ne hy,hi]
        rw [hx,hi] at hh
        refine ⟨ticket_edit hz hd hr hh,?_⟩
        cases f (G e).2 <;> simp [ticket,hz,hd,extend,hu]
    · by_cases hy : (G e).2 = i
      · rw [hy,update_self,update_of_ne hx,hi,ticket_reverse,ticket_reverse _ _ _ _ _ none]
        rw [hy,hi] at hh
        refine ⟨ticket_edit hz hd hr (late_reverse.mp hh),?_⟩
        cases f (G e).1 <;> simp [ticket,hz,hd,extend,hu]
      · rw [update_of_ne hx,update_of_ne hy]
        exact ⟨le_rfl,hh⟩
  exact ⟨sum_le_sum fun e _ => (ha e).1,fun e => (ha e).2⟩

theorem fresh (hf : Forest G w u h f) (hi : f i = none) (R : ℝ) :
    fees G u (some i) f R 0 = fees G u none f R 0 ∧ Future G w u (some i) f 0 := by
  have he j a (hj : f j = some a) : i ≠ a.1 := by
    intro h'
    have ho := hf.root hj
    simp [occupied,← h',hi] at ho
  have hx e : charge G u (some i) f R 0 e = charge G u none f R 0 e ∧
      late 0 (events G w u (some i) f e) := by
    unfold charge events
    cases ha : f (G e).1 <;> cases hb : f (G e).2
    · exact ⟨rfl,late_none _⟩
    · simp [ticket,ticketFee,he _ _ hb]
    · simp [ticket,ticketFee,he _ _ ha]
    · exact ⟨rfl,late_none _⟩
  exact ⟨sum_congr rfl fun e _ => (hx e).1,fun e => (hx e).2⟩

end WLMI.Ball
end

/-!
# Region growth at the discrete event times

If the boundary is still too large at the next event, the volume has
grown by at least the factor exp(rate × elapsed). Thus only events
inside the radius can be accepted. No logarithm is computed by the code.
-/
noncomputable section
namespace WLMI.Ball
open Finset Function
variable {m n : ℕ}

def stock (m : ℕ) (u : Wt n) := (m:ℝ) + ∑ e, u e

structure Rate (m : ℕ) (u : Wt n) (h R : ℝ) : Prop where
  pos : 0 < R
  radius : 0 ≤ h
  aux : ∀ i, 0 ≤ u i
  cap : stock m u ≤ Real.exp (R*h)

structure Idle (G : Graph m n) (w u : Wt n) (h R : ℝ) (f : Labels m n) (k : ℕ) : Prop where
  forest : Forest G w u h f
  paid : fees G u none f R 0 + R*k ≤ R * stock m u

structure Active (G : Graph m n) (w u : Wt n) (h R : ℝ) (f : Labels m n) (k : ℕ)
    (r : Root m) (t V : ℝ) : Prop where
  forest : Forest G w u h f
  paid : fees G u r f R t + R*(V+k) ≤ R * stock m u
  grows : Real.exp (R*t) ≤ V
  ready : Future G w u r f t

variable {G : Graph m n} {w u : Wt n} {z a b : Mark m n} {i j : Fin m}
  {e : Fin n} {f : Labels m n} {r : Root m} {R h t t' V : ℝ} {k : ℕ}
  {x : Key × Event m n}

theorem begin_idle (G : Graph m n) (w u : Wt n) (h R : ℝ) :
    Idle G w u h R (fun _ => none) m := by
  refine ⟨⟨by simp,by simp,by simp,by simp⟩,?_⟩
  simp only [fees,charge,ticketFee,stock,← mul_sum]
  exact le_of_eq (by ring)

theorem Idle.skip (hf : Idle G w u h R f (k+1)) (hr : Rate m u h R) :
    Idle G w u h R f k :=
  ⟨hf.forest,(add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) hr.pos.le)).trans
    hf.paid⟩

theorem Idle.begin (hf : Idle G w u h R f (k+1)) (hr : Rate m u h R) (hi : f i = none) :
    Active G w u h R (update f i (some (blank n i))) k (some i) 0 1 := by
  obtain ⟨hc,ht⟩ := fresh hf.forest hi R
  obtain ⟨ha,hb⟩ := edited (z:=blank n i) rfl rfl hr.pos.le hi hr.aux ht
  refine ⟨hf.forest.grow hi (.inr rfl) (blank_ok ..) hr.radius (Nat.zero_le _),?_,
    by simp,hb⟩
  dsimp only [blank] at ha
  rw [hc] at ha
  have hh := hf.paid
  push_cast at hh
  dsimp only [blank] at *
  linarith only [ha,hh]

theorem Active.delay (hf : Active G w u h R f k r t V) (t' : ℝ) :
    fees G u r f R t' + R*(V+(t'-t)*width G w u r f+k) ≤ R * stock m u := by
  linarith only [hf.paid,elapsed G w u r f R t t']

theorem Active.endBall (hf : Active G w u h R f k r t V) (hr : Rate m u h R)
    (ht : Future G w u r f t')
    (hs : width G w u r f ≤ R*(V+(t'-t)*width G w u r f)) :
    Idle G w u h R f k := by
  refine ⟨hf.forest,?_⟩
  linarith only [hf.delay t',close hr.pos.le hr.aux ht,hs]

theorem increase (_hr : 0 < R) (ht : t ≤ t') (he : Real.exp (R*t) ≤ V)
    {d : ℝ} (hd' : 0 ≤ d) (hd : R*(V+(t'-t)*d) < d) :
    Real.exp (R*t') ≤ V+(t'-t)*d := by
  let y := V+(t'-t)*d
  have ha := mul_le_mul_of_nonneg_left hd.le (sub_nonneg.mpr ht)
  have hc : 0 < y := by
    by_contra! hn
    have hv : 0 < V := (Real.exp_pos _).trans_le he
    exact (add_pos_of_pos_of_nonneg hv (mul_nonneg (sub_nonneg.mpr ht) hd')).not_ge hn
  have hx : Real.exp (R*t) ≤ y*Real.exp (-(R*(t'-t))) := by
    apply (he.trans ?_)
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hc.le)
    dsimp [y]; linarith
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),← Real.exp_add] at hx
  exact (congrArg Real.exp (by ring : R*t' = R*t + R*(t'-t))).trans_le hx

theorem enters {h' : ℝ} (h : events G w u r f e = some x) (hf : Forest G w u h' f) :
    let i := x.2.1
    let z := x.2.2
    f i = none ∧ r = some z.1 ∧ occupied f z.1 ∧ real x.1 = z.2.1 ∧
      Route G w u i z ∧ z.2.2.2.length ≤ count f := by
  unfold events ticket at h
  split at h
  · rename_i a ha hb
    split at h
    · rename_i he
      cases h
      exact ⟨hb,he,hf.root (z:=a) ha,rfl,(hf.reach ha).forward, hf.length (z:=a) ha⟩
    · contradiction
  · rename_i b ha hb
    split at h
    · rename_i he
      cases h
      exact ⟨ha,he,hf.root (z:=b) hb,rfl,(hf.reach hb).backward, hf.length (z:=b) hb⟩
    · contradiction
  · contradiction

theorem Active.resume (hf : Active G w u h R f k r t V) (hr : Rate m u h R)
    (hx : events G w u r f e = some x) (ht : Future G w u r f (real x.1))
    (hs : R*(V+(real x.1-t)*width G w u r f) < width G w u r f) :
    Active G w u h R (update f x.2.1 (some x.2.2)) k r (real x.1)
      (V+(real x.1-t)*width G w u r f) := by
  obtain ⟨hi,hz,ho,hd,hp,hl⟩ := enters hx hf.forest
  obtain ⟨hu,hg⟩ := edited hz hd hr.pos.le hi hr.aux ht
  have hh := hf.delay (real x.1)
  have he := increase hr.pos (hf.ready e x hx) hf.grows (width_nonneg G w u r f) hs
  have hm : real x.1 ≤ h := by
    apply le_of_mul_le_mul_left _ hr.pos
    apply Real.exp_le_exp.mp
    apply he.trans
    apply le_trans _ hr.cap
    apply le_of_mul_le_mul_left _ hr.pos
    linarith only [hh,fees_nonneg hr.pos.le hr.aux ht,
      mul_nonneg hr.pos.le (Nat.cast_nonneg (α:=ℝ) k)]
  rw [hd] at hm
  exact ⟨hf.forest.grow hi (.inl ho) hp hm hl,by linarith only [hu,hh],he,hg⟩

end WLMI.Ball
end
