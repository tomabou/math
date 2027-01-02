import NR15.Root.HtSweep

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Guard
open NR15.Control
open NR15.Summit (Past Clear Shift Visit Trims positive each_row charges first_charge)
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F}
  {k n h j g : ℕ} {σ δ : ℝ} {u v z y : t.Snapshot}
  {c b : Counts} {l m : List ℕ} {ds : List (Selection t.pairs)}
variable {S X : Type} {I : Type} {s x s' : S} {U : I → Stage F} {J : I → S}
  {a : System F S X} {d : Plan}


theorem short_initial (t : Stage F) :
    240232*h₀ t*logFactor t.rows + 2 + logFactor t.rows ≤ maxClock t := by
  have q := Nat.mul_le_mul_right (logFactor t.rows) (h₀_pos t)
  have p := logFactor_pos t.rows
  unfold maxClock
  rw [mul_assoc,mul_left_comm (h₀ t)]
  omega

structure Good (a : System F S X) (t : Stage F) (s : S) : Prop where
  ok : a.ok t s
  clear : Clear t (a.shown t s)
  trace : ∃ b l, Past t (a.shown t s) b l ∧ (a.tick s:ℝ) ≤ 2*Cost.roots l

theorem Good.buffer (q : Good a t s) :
    a.tick s + 2 + logFactor t.rows ≤ maxClock t := by
  obtain ⟨b,l,u,w⟩ := q.trace
  have k := (u.bounds t.bounds.2.1 t.full t.gap rfl t.vertices).1
  change Cost.roots l ≤ 120116 * Real.sqrt t.rows * (logFactor t.rows:ℝ) at k
  have j : (a.tick s:ℝ) ≤ 240232*(h₀ t:ℝ)*logFactor t.rows := by
    have h : Real.sqrt t.rows ≤ (h₀ t:ℝ) :=
      Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _,by exact_mod_cast h₀_lower t⟩
    linarith only [w,k,mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) (logFactor t.rows))]
  have e : a.tick s ≤ 240232*h₀ t*logFactor t.rows := by exact_mod_cast j
  have := short_initial t
  omega

theorem Good.room (q : Good a t s) : a.tick s < maxClock t := by have := q.buffer; omega

theorem visit (w : a.Chain t s g x l ds σ) : Visit t (a.read t s) g (a.shown t x) l ds := by
  obtain ⟨o,y,e⟩ := w.out
  obtain ⟨ρ,h,p,rfl'⟩ := a.show_eq t x o
  rw [rfl',y]
  rw [y] at h p
  exact ⟨e,ρ,h,p,rfl⟩

theorem min_price (d : Plan) (b : Counts) (w : a.Chain t s g x l ds σ) :
    d.call t g ≤ d.price t b l := by
  unfold Plan.price
  refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (d.flip_ge t) (by positivity)))
  cases w with
  | last => simp
  | @more _ _ _ l _ _ _ _ _ _ _ _ =>
    rw [List.map_cons,List.sum_cons]
    exact le_add_of_nonneg_right (charges d t l)

structure Helm (a : System F S X) (d : Plan) where
  limit : ℕ
  same : ∀ t, a.limit t = t.limit limit
  fst : Stage F → S
  credit : Stage F → S → ℝ
  cap : Stage F → ℕ
  move : Stage F → S → ℕ × S
  cost : Stage F → S → ℝ
  initial : ∀ t, a.ok t (fst t) ∧ a.tick (fst t) = 0 ∧ a.read t (fst t) = t.first ∧ credit t (fst t) ≤ d.up t
  hold : ∀ t s, a.ok t s → 0 ≤ credit t s
  ask : ∀ t s j, a.allowed t s j → 0 < j → j ≤ t.rows →
    a.bill t s j + credit t (a.ask t s j).2 ≤
      credit t s + d.call t j + d.flip t*(a.changed t s j).card
  advance : ∀ t s, Good a t s → cap t < (a.shown t s).live.card →
    let z := move t s
    a.ok t z.2 ∧ a.tick z.2 = a.tick s + 1 ∧ Shift t (a.shown t s) (a.read t z.2) z.1 ∧
      1 ≤ cost t s ∧ cost t s + credit t z.2 ≤ credit t s + d.call t z.1

end Guard
end NR15.Root.High

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Guard
open NR15.Control
open NR15.Summit (Past Clear Shift Visit Trims positive each_row charges first_charge)
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F}
  {k n h j g : ℕ} {σ δ : ℝ} {u v z y : t.Snapshot}
  {c b : Counts} {l m : List ℕ} {ds : List (Selection t.pairs)}
variable {S X : Type} {I : Type} {s x s' : S} {U : I → Stage F} {J : I → S}
  {a : System F S X} {d : Plan}

namespace Helm
variable (w : Helm a d)


def finish (_ : Helm a d) (t : Stage F) (s : S) (g : ℕ) := a.sweep t s g
def fee (_ : Helm a d) (t : Stage F) (s : S) (g : ℕ) := d.call t 1 + a.tally t s g

theorem fee_one (p : a.allowed t s g) (q : g ≤ t.rows) : 1 ≤ w.fee t s g := by
  unfold fee
  linarith only [a.covers p q,positive d t 1,Nat.cast_nonneg (α:=ℝ) t.rows]

theorem settle (p : a.allowed t s g) (h : 0 < g) (q : g ≤ t.rows) :
    ∃ l ds, Visit t (a.read t s) g (a.shown t (w.finish t s g)) l ds ∧
       a.ok t (w.finish t s g) ∧
       (a.tick (w.finish t s g):ℝ) + 1 ≤ (a.tick s:ℝ) + 2*Cost.roots l ∧
       ∀ b : Counts, b.added+b.removed = lengths ds →
         d.call t g ≤ d.price t b l ∧
         w.fee t s g + w.credit t (w.finish t s g) ≤ w.credit t s + 5*d.price t b l := by
  obtain ⟨l,ds,b,c,e⟩ := a.result p h q
  refine ⟨l,ds,visit c,c.out.1,?_,fun b n => ⟨min_price d b c,?_⟩⟩
  · obtain ⟨w₀,r,j⟩ := c.clock
    rw [finish,w₀,Nat.cast_add]
    linarith only [r,Nat.one_le_cast (α:=ℝ) |>.mpr j]
  have k := c.reserve (w:=w.credit t) (f:=d.call t) (p:=d.flip t) (w.ask t)
  rw [← n,Nat.cast_add] at k
  have z := min_price d b c
  have y := first_charge d t h
  obtain ⟨e₁,e₂⟩ := each_row d t
  unfold finish fee
  unfold Plan.price at z ⊢
  linarith only [k,e,z,y,e₁,e₂]

def first (t : Stage F) := w.finish t (w.fst t) 1
def grant (t : Stage F) (s : S) := w.credit t s / 16

theorem begins (t : Stage F) : Good a t (w.first t) ∧
    (∃ b l, Past t (a.shown t (w.first t)) b l ∧
      w.grant t (w.first t) ≤ d.up t + d.price t b l) ∧
    w.fee t (w.fst t) 1 ≤ 700000*d.up t := by
  obtain ⟨v,j,k,x⟩ := w.initial t
  have z := t.bounds.2.1
  have d₀ : a.allowed t (w.fst t) 1 :=
    ⟨v,by intro; have := short_initial t;omega⟩
  obtain ⟨l,ds,m,f,o,q⟩ := w.settle d₀ Nat.one_pos z
  rw [j,Nat.cast_zero] at o
  rw [k] at m
  obtain ⟨clr,pre,r⟩ := m.clear_first
  obtain ⟨p,y⟩ := q _ r
  have b := d.total pre
  have e := w.hold _ _ f
  have u := w.fee_one d₀ z
  have h := positive d t 1
  have i := d.room t
  unfold first
  refine ⟨⟨f,clr,_,_,pre,by linarith only [o]⟩,⟨_,_,pre,?_⟩,?_⟩
  · unfold grant
    linarith only [y,u,x,p,h,i]
  linarith only [e,y,x,b,i]

end Helm
end Guard
end NR15.Root.High

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Guard
open NR15.Control
open NR15.Summit (Past Clear Shift Visit Trims positive each_row charges first_charge)
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F}
  {k n h j g : ℕ} {σ δ : ℝ} {u v z y : t.Snapshot}
  {c b : Counts} {l m : List ℕ} {ds : List (Selection t.pairs)}
variable {S X : Type} {I : Type} {s x s' : S} {U : I → Stage F} {J : I → S}
  {a : System F S X} {d : Plan}

namespace Helm
variable (w : Helm a d)


def go (t : Stage F) (s : S) := decide (w.cap t < (a.shown t s).live.card)
def next (t : Stage F) (s : S) :=
  if w.go t s then w.finish t (w.move t s).2 (w.move t s).1 else s
def due (t : Stage F) (s : S) :=
  if w.go t s then 1 + (w.cost t s + w.fee t (w.move t s).2 (w.move t s).1)/16 else idle t

theorem launch (p : Good a t s) (h : w.go t s = true) :
    a.allowed t (w.move t s).2 (w.move t s).1 ∧ a.tick (w.move t s).2 = a.tick s + 1 ∧
    Shift t (a.shown t s) (a.read t (w.move t s).2) (w.move t s).1 ∧
    1 ≤ w.cost t s ∧ w.cost t s + w.credit t (w.move t s).2 ≤
      w.credit t s + d.call t (w.move t s).1 := by
  obtain ⟨y,e,j,u,r⟩ := w.advance t s p (of_decide_eq_true h)
  refine ⟨⟨y,?_⟩,e,j,u,r⟩
  intro _
  have := p.buffer
  omega

theorem idle_at (t : Stage F) (s : S) (h : w.go t s ≠ true) :
    w.next t s = s ∧ w.due t s = idle t := by
  rw [next,due,ite_eq_right h,ite_eq_right h]
  exact ⟨rfl,rfl⟩

theorem due_one (p : Good a t s) : 1 ≤ w.due t s := by
  by_cases h : w.go t s = true
  · obtain ⟨z,_,u,r,_⟩ := w.launch p h
    rw [due,ite_eq_left h]
    linarith only [r,w.fee_one z u.le]
  rw [(w.idle_at _ _ h).2]
  exact (each_row d t).1

theorem progress (p : Good a t s) (h : w.go t s = true)
    (pre : Past t (a.shown t s) c l) :
    Good a t (w.next t s) ∧
    ∃ b z, Past t (a.shown t (w.next t s)) (c.append b) (l++z) ∧
      0 < b.area+b.special ∧
      w.due t s + w.grant t (w.next t s) ≤ w.grant t s + d.price t b z := by
  obtain ⟨y,k₀,j,_,e⟩ := w.launch p h
  obtain ⟨m,ds,v,d₀,time,u⟩ := w.settle y j.pos j.le
  obtain ⟨z,b,k,q,r⟩ := j.advance p.clear pre v
  obtain ⟨f,o⟩ := u b r
  rw [next,due,ite_eq_left h,ite_eq_left h]
  refine ⟨⟨d₀,z,?_⟩,b,m,k,q,?_⟩
  · obtain ⟨a₀,l₀,g,h₀⟩ := p.trace
    obtain ⟨_,b₀,s₀,_⟩ := j.advance p.clear g v
    refine ⟨_,_,s₀,?_⟩
    rw [k₀,Nat.cast_add_one] at time
    rw [Cost.roots_append]
    linarith only [h₀,time]
  unfold grant
  linarith only [e,f,o,d.enough t j.pos,Summit.Work.two t]

theorem remain (p : Good a t s) : Good a t (w.next t s) := by
  by_cases h : w.go t s = true
  · obtain ⟨_,_,u,_⟩ := p.trace
    exact (w.progress p h u).1
  rw [(w.idle_at t s h).1];exact p

end Helm
end Guard
end NR15.Root.High

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Guard
open NR15.Control
open NR15.Summit (Past Clear Shift Visit Trims positive each_row charges first_charge)
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F}
  {k n h j g : ℕ} {σ δ : ℝ} {u v z y : t.Snapshot}
  {c b : Counts} {l m : List ℕ} {ds : List (Selection t.pairs)}
variable {S X : Type} {I : Type} {s x s' : S} {U : I → Stage F} {J : I → S}
  {a : System F S X} {d : Plan}

namespace Helm
variable (w : Helm a d)


def pack (_ : Helm a d) (t : Stage F) (s : S) := (t.rows,a.code t s)
def args (w : Helm a d) (t : Stage F) (s : S) (g : ℕ) := (w.pack t s,g)

structure Wired (w : Helm a d) : Prop where
  enter : Paced F Stage.input (fun t => w.args t (w.fst t) 1)
    d.up (fun t => a.limit t)
  test : ∀ {I : Type} (u : I → Stage F) (p : I → S), (∀ i, Good a (u i) (p i)) →
    Paced F (fun i => w.pack (u i) (p i)) (fun i => w.go (u i) (p i))
      (fun i => idle (u i)) (fun i => a.limit (u i))
  shift : ∀ {I : Type} (u : I → Stage F) (p : I → S), (∀ i, Good a (u i) (p i)) →
    (∀ i, w.go (u i) (p i) = true) →
    Paced F (fun i => w.pack (u i) (p i))
      (fun i => let z := w.move (u i) (p i); w.args (u i) z.2 z.1)
      (fun i => w.cost (u i) (p i)) (fun i => a.limit (u i))

variable {w}
theorem paid_finish {G : I → ℕ} (v : ∀ i, a.allowed (U i) (J i) (G i))
    (h : ∀ i, 0 < G i) (q : ∀ i, G i ≤ (U i).rows) :
    Paced F (fun i => w.args (U i) (J i) (G i))
      (fun i => w.pack (U i) (w.finish (U i) (J i) (G i)))
      (fun i => w.fee (U i) (J i) (G i)) (fun i => a.limit (U i)) := by
  have z := (a.paid_sweep v h q).mono (U:=fun i => w.fee (U i) (J i) (G i))
    (fun i => le_add_of_nonneg_left (positive ..))
  have p := Paced.input (a:=fun i => w.args (U i) (J i) (G i)) (F:=F)
    (T:=fun i => w.fee (U i) (J i) (G i)) (Q:=fun i => a.limit (U i))
  exact p.fst.fst.pair ((p.fst.fst.pair (p.fst.snd.pair p.snd)).seq z)

end Helm
end Guard
end NR15.Root.High

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Guard
open NR15.Control
open NR15.Summit (Past Clear Shift Visit Trims positive each_row charges first_charge)
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F}
  {k n h j g : ℕ} {σ δ : ℝ} {u v z y : t.Snapshot}
  {c b : Counts} {l m : List ℕ} {ds : List (Selection t.pairs)}
variable {S X : Type} {I : Type} {s x s' : S} {U : I → Stage F} {J : I → S}
  {a : System F S X} {d : Plan}

namespace Helm
variable (w : Helm a d)


theorem finish_sum (p : Good a t s) (e : w.go t s = true) :
    idle t ≤ (16:ℕ) * w.due t s ∧
    w.cost t s ≤ (16:ℕ) * w.due t s ∧
    w.fee t (w.move t s).2 (w.move t s).1 ≤ (16:ℕ) * w.due t s := by
  obtain ⟨ok,_,f,h,_⟩ := w.launch p e
  have y := a.covers ok f.le
  have z := positive d t 1
  rw [due,ite_eq_left e,Nat.cast_ofNat]
  unfold idle fee
  constructor
  · linarith only [y,z,h]
  constructor <;> linarith only [y,z,h,Nat.cast_nonneg (α:=ℝ) t.rows]

theorem due_test (p : Good a t s) : idle t ≤ (16:ℕ)*w.due t s := by
  by_cases e : w.go t s = true
  · exact (w.finish_sum p e).1
  rw [(w.idle_at t s e).2]
  exact le_mul_of_one_le_left (by unfold idle;positivity) (by norm_num)

variable {w}

theorem Wired.paid_open (r : Wired w) : Paced F Stage.input (fun t => w.pack t (w.first t))
    d.up (fun t => t.limit w.limit) := by
  have v := paid_finish (w:=w) (U:=id) (J:=w.fst) (G:=fun _ => 1)
    (fun t => ⟨(w.initial t).1,by intro;dsimp only [id];have := short_initial t;have := (w.initial t).2.1;omega⟩) (fun _ => Nat.one_pos) (fun t => t.bounds.2.1)
  exact (r.enter.seq (v.grow 700000 (fun t => by rw [Nat.cast_ofNat];exact (w.begins t).2.2))).cap
    (fun t => (w.same t).le)

theorem Wired.paid_active (r : Wired w) (v : ∀ i, Good a (U i) (J i))
    (b : ∀ i, w.go (U i) (J i) = true) :
    Paced F (fun i => w.pack (U i) (J i)) (fun i => w.pack (U i) (w.next (U i) (J i)))
      (fun i => w.due (U i) (J i)) (fun i => a.limit (U i)) := by
  have f := fun i => w.launch (v i) (b i)
  have x := paid_finish (w:=w) (U:=U) (J:=fun i => (w.move (U i) (J i)).2)
    (G:=fun i => (w.move (U i) (J i)).1) (fun i => (f i).1) (fun i => (f i).2.2.1.pos)
    (fun i => (f i).2.2.1.le)
  have y := fun i => w.finish_sum (v i) (b i)
  exact (((r.shift U J v b).grow 16 (fun i => (y i).2.1)).seq
    (x.grow 16 (fun i => (y i).2.2))).congr (fun i => by rw [next,ite_eq_left (b i)])


end Helm
end Guard
end NR15.Root.High

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Guard
open NR15.Control
open NR15.Summit (Past Clear Shift Visit Trims positive each_row charges first_charge)
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F}
  {k n h j g : ℕ} {σ δ : ℝ} {u v z y : t.Snapshot}
  {c b : Counts} {l m : List ℕ} {ds : List (Selection t.pairs)}
variable {S X : Type} {I : Type} {s x s' : S} {U : I → Stage F} {J : I → S}
  {a : System F S X} {d : Plan}

namespace Helm
variable (w : Helm a d)


namespace Wired
variable {w} (r : Wired w)
include r

theorem pay (v : ∀ i, Good a (U i) (J i)) :
    Paced F (fun i => w.pack (U i) (J i)) (fun i => w.pack (U i) (w.next (U i) (J i)))
      (fun i => w.due (U i) (J i)) (fun i => (U i).limit w.limit) := by
  refine Paced.cap (Q:=fun i => a.limit (U i)) ?_ (fun i => (w.same (U i)).le)
  refine Paced.split (fun i => w.due_one (v i))
    ((r.test U J v).grow 16 (fun i => w.due_test (v i))) ?_ ?_
  · exact r.paid_active (fun i => v i.val) (fun i => i.property)
  · exact Paced.input.congr (fun i => by rw [(w.idle_at _ _ i.property).1])

omit r in
def pilot (y : Wired w) : Pilot F S (ℕ × X) where
  scale := d
  limit := w.limit
  encode := w.pack
  snap := a.shown
  first := w.first
  next := w.next
  go := w.go
  due := w.due
  grant := w.grant
  ok := Good a
  start t := (w.begins t).1
  stay _ _ h := w.remain h
  done t s _ k := ⟨(w.idle_at t s k).1,(w.idle_at t s k).2.le⟩
  pos t s h := div_nonneg (w.hold t s h.ok) (by norm_num)
  one _ _ h := w.due_one h
  open₀ t := (w.begins t).2.1
  grow _ _ h g _ _ u := (w.progress h g u).2
  openPaid := y.paid_open
  advancePaid _ _ := y.pay

def finalState (r : Wired w) (t : Stage F) := r.pilot.stop t

theorem cost_bound :
    Paced F Stage.input (fun t => w.pack t (r.finalState t))
      (fun t => t.bill d.exponent (d.degree+1)) (fun t => t.limit w.limit) :=
  r.pilot.execute

theorem reached (t : Stage F) :
    Good a t (r.finalState t) ∧ (a.shown t (r.finalState t)).live.card ≤ w.cap t := by
  refine ⟨r.pilot.at_point t _,le_of_not_gt fun h => ?_⟩
  exact (r.pilot.out t).2.1 (decide_eq_true h)
end Wired


end Helm
open NR15.Flag NR15.Tier.Study
structure Link (w : Helm a d) where
  wired : w.Wired
  bound : ℕ
  stop : ∀ t : Stage F, w.cap t ≤ bound*radius t
  frame : Stage F → S → Digit.Frame F
  read : ∀ (t : Stage F) (s : S), Good a t s → t.read (frame t s) = a.shown t s
  trimmed : ∀ (t : Stage F) (s : S), Good a t s → Station.Trimmed t (frame t s) (span t)
  exportPaid :
    Paced F (fun t => w.pack t (wired.finalState t))
      (fun t => Digit.bare (frame t (wired.finalState t))) d.up (fun t => t.limit w.limit)

namespace Link
variable {w : Helm a d}
def exit (v : Link w) : Summit.Exit F d.exponent where
  last t := v.frame t (v.wired.finalState t)
  small := v.bound
  degree := d.degree+1
  delay := w.limit
  paid := v.wired.cost_bound.seq (v.exportPaid.grow d.coeff d.display)
  state t := v.trimmed _ _ (v.wired.reached t).1
  short t := by
    rw [v.read _ _ (v.wired.reached t).1]
    exact (v.wired.reached t).2.trans (v.stop t)
  past t := by
    rw [v.read _ _ (v.wired.reached t).1]
    obtain ⟨c,_,q,_⟩ := (v.wired.reached t).1.trace
    exact ⟨c,q.path⟩
  done t := by
    rw [v.read _ _ (v.wired.reached t).1]
    exact (v.wired.reached t).1.clear
end Link


end Guard
end NR15.Root.High
