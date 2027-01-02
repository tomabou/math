import NR53.AlarmDelay
import NR53.AlarmMargin
import NR53.RelayEngine

/-! Only prices and speeds within the two physical dimensions matter. This permits arrays with varying defaults, including the appended source row. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm.Relay
open Finset

section
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j h r s t w c l d : ℕ}

section
variable {u : Plan} {z : Banks} {P : Clocks} {K : Keys} {Q V : Axis}

def Same (u : Plan) (Q Q' : Axis) := ∀ b j, j < sources u b → Q b j = Q' b j

variable {Q' V' : Axis}

theorem Same.slack (e : Same u Q Q') {x : Addr} (l : legal u x) :
    slackAt Q x = slackAt Q' x := by rw [slackAt,slackAt,e _ _ l.1,e _ _ l.2]

theorem Same.symm (e : Same u Q Q') : Same u Q' Q := fun b j l => (e b j l).symm

theorem visible (a : Synced u P K t Q V) (e : Same u Q Q') (r : Same u V V') :
    Synced u P K t Q' V' := by
  refine ⟨a.covers,fun b j l => ?_,⟨?_,a.clocks.2⟩,?_,?_⟩
  · rw [← r _ _ l];exact a.rates _ _ l
  · intro b j l
    rw [← e _ _ l,← r _ _ l]
    exact a.clocks.1 _ _ l
  · intro x l k
    rw [← e _ _ l.1,← r _ _ l.1]
    exact a.sound x l k
  · intro x l
    rw [← e.slack l,← r _ _ l.1]
    exact a.complete _ l

theorem same_ceiling (a : Ceiling u t h Q) (e : Same u Q Q') :
    Ceiling u t h Q' := by
  intro b j l;rw [← e _ _ l];exact a _ _ l

end

/-! An executable clock state contains only the plan, elapsed time, and two banks. The mathematical prices, rates, key table and unused horizon are proofs of consistency. -/
section
variable {u : Plan} {z : Banks} {P : Clocks} {K : Keys} {Q V : Axis}
  {a : Front.Drive F} {v : Held.Frame F} {g : Routing}

abbrev Book := Plan × ℕ × Banks
abbrev Value := ℕ × ℤ × Record
abbrev State := Book × Value
abbrev Order := (ℕ × Bool × ℕ × ℕ) × ℤ × ℕ × Routing
abbrev Job (F : Type) := Book × Order × Held.Frame F

def tag (q : Order) := q.1.1
def dir (q : Order) := q.1.2.1
def interval (q : Order) := q.1.2.2
def axis (q : Order) := (interval q).1
def rate (q : Order) := q.2.1
def stop (q : Order) := q.2.2.1
def routes (q : Order) := q.2.2.2
def empty : Value := (0,0,nil)

structure Data where
  price : Axis
  speed : Axis
  clocks : Clocks
  keys : Keys
  left : ℕ

def load (u : Plan) (a : Data) := (stock u a.keys).card
def tariff (u : Plan) (w : ℕ) := overhead (rows u) (cols u) + w

structure Agree (x : Book) (d : Data) : Prop where
  size : Sized x.1
  small : Small x.1
  fit : Fits x.1 (overhead (rows x.1) (cols x.1))
  margin : Room x.1 d.clocks d.left
  top : Ceiling x.1 x.2.1 d.left d.price
  both : Both x.1 d.clocks d.keys x.2.2
  synced : Synced x.1 d.clocks d.keys x.2.1 d.price d.speed

def beginning (a : Initial) : State :=
  (((boot a).1,0,(boot a).2),empty)

def fresh (a : Initial) : Data :=
  ⟨side a.2,idle,startClocks a.1.1 a.1.2.1 a.2,zeroKeys,a.1.2.2⟩

theorem initial (a : Initial) : Agree (beginning a).1 (fresh a) :=
  ⟨right_size,small_design,fits_design,init_room,init_ceiling,start_ok right_size,
    init_synced⟩

@[simp] theorem empty_load (a : Initial) : load (beginning a).1.1 (fresh a) = 0 := by
  simp [load,fresh,zeroKeys]

theorem tariff_pos : 0 < tariff u w :=
  Nat.lt_of_lt_of_le overhead_one (Nat.le_add_right _ _)

theorem Agree.fits {x : Book} {d : Data} (h : Agree x d) :
    Fits x.1 (tariff x.1 w:ℝ) := by
  have a : (overhead (rows x.1) (cols x.1):ℝ) ≤ tariff x.1 w :=
    Nat.cast_le.mpr (Nat.le_add_right _ _)
  exact fun b => ⟨(h.fit b).1.trans a,(h.fit b).2.trans a⟩

end

end

/-! Four clock operations. A speed assignment is distinguished from an activation boundary, and a quote never needs the materialized matrix. A jump calls the online contact scanner with the current physical frame. -/
section
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j h r s t w c l : ℕ}
variable {u : Plan} {z : Banks} {P : Clocks} {K : Keys} {Q V : Axis}
  {a : Front.Drive F} {v : Held.Frame F} {g : Routing}
variable {x : Book} {d d' : Data} {q : Order} {p : Scan F} {r₀ : Jump} {y : State} {B : ℝ}

def swingNow (x : Book) (q : Order) : State :=
  ((x.1,x.2.1,adjust x.1 x.2.2 (dir q) (interval q) (rate q)),empty)
def flipNow (x : Book) (q : Order) : State :=
  ((x.1,x.2.1,refreshed x.1 x.2.2 x.2.1 (dir q) (axis q) (rate q)),empty)
def quoteNow (x : Book) (q : Order) : State :=
  (x,0,quote x.1 x.2.2 x.2.1 (dir q) (axis q),nil)
def stepNow (x : Book) (r : Jump) : State :=
  ((x.1,x.2.1+r.1,r.2.1),r.1,0,r.2.2)
def submit (x : Book) (q : Order) (v : Held.Frame F) : Gadget F × Banks × ℕ :=
  ((x.1,routes q,v),x.2.2,stop q)
def jumpNow (p : Scan F) (x : Book) (q : Order) (v : Held.Frame F) :=
  stepNow x (p.run (submit x q v)).1
def serve (p : Scan F) (x : Book) (q : Order) (v : Held.Frame F) : State :=
  if tag q = 0 then swingNow x q else
  if tag q = 1 then flipNow x q else
  if tag q = 2 then jumpNow p x q v else quoteNow x q

def shift (d : Data) (q : Order) : Data :=
  ⟨d.price,retune d.speed (dir q) (interval q) (rate q),
    shifted d.clocks (dir q) (interval q) (rate q),d.keys,d.left⟩
def changeAt (x : Book) (d : Data) (q : Order) : Data :=
  let m := axis q
  let b := dir q
  let v := rate q
  let w := freshKey x.1.1 x.2.1 (d.price b m) v
  ⟨d.price,retune d.speed b (m,m+1) v,shifted d.clocks b (m,m+1) v,
    reset d.keys b m w,d.left⟩
def tick (a : Front.Drive F) (d : Data) (r : Jump) (K : Keys) : Data :=
  ⟨flow (frontPrice a) (frontSpeed a) r.1,frontSpeed a,laterBoth d.clocks r.1,K,
    d.left-r.1⟩

def Work (x : Book) (d : Data) (q : Order) :=
  (interval q).2 ≤ sources x.1 (dir q) ∧ Rate (rate q) ∧
    SameActive x.1 d.speed (shift d q).speed

def Entry (x : Book) (d : Data) (q : Order) :=
  axis q < sources x.1 (dir q) ∧ Rate (rate q) ∧
    (rate q = -1 ↔ d.speed (dir q) (axis q) ≠ -1)

theorem Agree.swing (e : Agree x d) (g : Work x d q) :
    Agree (swingNow x q).1 (shift d q) :=
  ⟨e.size,e.small,e.fit,e.margin.adjust,e.top,e.both.adjust,e.synced.reuse g.1 g.2.1 g.2.2⟩

theorem Agree.flip (e : Agree x d) (g : Entry x d q) :
    Agree (flipNow x q).1 (changeAt x d q) :=
  ⟨e.size,e.small,e.fit,e.margin.adjust,e.top,e.both.refreshed e.synced e.size g.1,
    e.synced.refresh g.1 (e.top.strict g.1) g.2.1⟩

theorem Agree.quote (e : Agree x d) (g : axis q < sources x.1 (dir q)) :
    (quoteNow x q).2.2.1 = d.price (dir q) (axis q) :=
  e.synced.quote e.both g

/-! For an interval change, charge only one logarithmic operation. For an activation boundary, add the opposite padded width. For a jump, use the actual stack execution cost of this one call. -/
section
variable {a₁ : I → Job F} {w₁ : I → ℕ} {x₁ : X → Book} {q₁ : X → Order}

def border (u : Plan) (q : Order) :=
  if tag q = 1 then width u (dir q) else 0

def runCost (p : Scan F) (x : Book) (q : Order) (v : Held.Frame F) :=
  if tag q = 2 then (p.run (submit x q v)).2 else 0

def used (p : Scan F) (x : Book) (q : Order) (v : Held.Frame F) (w : ℕ) :=
  (1+border x.1 q)*tariff x.1 w + runCost p x q v

def fee (p : Scan F) (a : Job F) (w : ℕ) : ℝ :=
  used p a.1 a.2.1 a.2.2 w

theorem tariff_le : tariff x.1 w ≤ used p x q v w := by
  rw [used,add_mul,one_mul];omega

theorem fee_one (p : Scan F) (a : Job F) (w : ℕ) : 1 ≤ fee p a w :=
  Nat.one_le_cast.mpr (tariff_pos.trans_le tariff_le)

theorem loop_le (b : tag q = 1) :
    width x.1 (dir q) * tariff x.1 w ≤ used p x q v w := by
  rw [used,add_mul,border,ite_eq_left b];omega

theorem scan_le (b : tag q = 2) :
    (p.run (submit x q v)).2 ≤ used p x q v w := by
  rw [used,runCost,ite_eq_left b];omega

theorem expand_fit {p : Scan F} {a : Job F} (e : Fits a.1.1 (tariff a.1.1 w:ℝ)) :
    Fits a.1.1 (fee p a w) := by
  have b : (tariff a.1.1 w:ℝ) ≤ fee p a w := Nat.cast_le.mpr tariff_le
  exact fun i => ⟨(e i).1.trans b,(e i).2.trans b⟩

end

/-! A jump may be requested when the physical prices and slopes coincide with the reference drive. The deadline must lie within the remaining horizon. The post-state has the same plan and the advanced prices. -/
structure Movable (x : Book) (d : Data) (q : Order) (v : Held.Frame F)
    (w : ℕ) (a : Front.Drive F) : Prop where
  dims : shape x.1 a
  prices : Same x.1 d.price (frontPrice a)
  rates : Same x.1 d.speed (frontSpeed a)
  supplied : stop q = deadline a
  left : deadline a ≤ d.left
  parity : Common x.1 (frontPrice a) (frontSpeed a) a.2.1
  positive : 0 < delta a
  board : Ready x.1 a (routes q) v w

theorem Movable.prepared (e : Movable x d q v w a) (s : Agree x d) :
    Prepared x.1 a d.clocks d.keys x.2.2 x.2.1 :=
  ⟨e.dims,s.size,s.margin.less e.left,s.both,visible s.synced e.prices e.rates,e.parity,
    e.positive⟩

theorem Movable.ok (e : Movable x d q v w a) (s : Agree x d)
    (r : Moved x.1 a d.clocks d.keys x.2.1 r₀ k) :
    ∃ L, Agree (stepNow x r₀).1 (tick a d r₀ L) ∧
      load x.1 (tick a d r₀ L) + k = load x.1 d := by
  have b : r₀.1 ≤ d.left :=
    r.correct.trans_le (((ticks_rectangle e.dims).mp le_rfl).1.trans e.left)
  have p : r₀.1 + (d.left-r₀.1) ≤ d.left := by omega
  obtain ⟨L,t,c,g⟩ := r.next
  exact ⟨L,⟨s.size,s.small,s.fit,s.margin.advance p,
    (same_ceiling s.top e.prices).advance p (e.prepared s).clocks.rates,t,g⟩,c⟩

theorem Movable.output (e : Movable x d q v w a) (s : Agree x d)
    (j : Performs p c) :
    let y := p.run (submit x q v)
    ∃ k, Moved x.1 a d.clocks d.keys x.2.1 y.1 k ∧
      (y.2:ℝ) ≤ c * scanCost k (tariff x.1 w) := by
  unfold submit
  rw [e.supplied]
  exact j _ _ _ _ _ _ _ _ _ _ (e.prepared s) e.board s.fits
    (Nat.cast_le.mpr (Nat.le_add_left _ _))

end

end NR53.Alarm.Relay
