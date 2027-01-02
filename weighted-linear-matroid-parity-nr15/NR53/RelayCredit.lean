import NR53.RelayOrder

/-! A registration pays for at most one stack deletion. The credit stored after one call is available to the next call and is never part of the physical memory. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm.Relay
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j h r s t w c l : ℕ}
variable {u : Plan} {z : Banks} {P : Clocks} {K : Keys} {Q V : Axis}
  {a : Front.Drive F} {v : Held.Frame F} {g : Routing}
variable {x : Book} {d d' : Data} {q : Order} {p : Scan F} {r₀ : Jump} {y : State} {B : ℝ}

def credit (c w : ℕ) (u : Plan) (d : Data) := c * load u d * tariff u w
def charge (c w : ℕ) (u : Plan) (q : Order) :=
  (c+1)*(1+border u q)*tariff u w

theorem adjust_credit (n a b c j t : ℕ) (l : b ≤ a+j) :
    (1+j)*t + n + c*b*t ≤ (c+1)*(1+j)*t + c*a*t + n := by
  have h := Nat.mul_le_mul_right t (Nat.mul_le_mul_left c l)
  nlinarith only [h,Nat.zero_le (c*t)]

theorem regular (e : tag q ≠ 2) (l : load x.1 d' ≤ load x.1 d + border x.1 q) :
    used p x q v w + credit c w x.1 d' ≤ charge c w x.1 q + credit c w x.1 d := by
  rw [used,runCost,ite_eq_right e]
  exact adjust_credit _ _ _ _ _ _ l

theorem jump_credit (n a b c k t : ℕ) (l : b+k = a) (v : n ≤ c*((k+1)*t)) :
    (1+0)*t + n + c*b*t ≤ (c+1)*(1+0)*t + c*a*t := by
  rw [← l];nlinarith only [v]

theorem special (e : tag q = 2) (l : load x.1 d' + k = load x.1 d)
    (r : ((p.run (submit x q v)).2:ℝ) ≤ c * scanCost k (tariff x.1 w)) :
    used p x q v w + credit c w x.1 d' ≤ charge c w x.1 q + credit c w x.1 d := by
  have f : border x.1 q = 0 := by simp [border,e]
  rw [used,charge,f,runCost,ite_eq_left e]
  unfold scanCost at r
  exact jump_credit _ _ _ _ _ _ l (by exact_mod_cast r)

theorem change_load (s : Sized x.1) (g : tag q = 1) :
    load x.1 (changeAt x d q) ≤ load x.1 d + border x.1 q := by
  rw [border,ite_eq_left g]
  unfold load changeAt
  exact (reset_stock s).trans (Nat.add_le_add_left (by split <;> omega) _)

@[simp] theorem same_plan :
    (serve p x q v).1.1 = x.1 := by
  unfold serve;split_ifs <;> rfl

/-! Safety and the mathematical effect of each physical instruction. The jump result is connected to the full numerical move, not only to a local candidate predicate. -/
def Legal (x : Book) (d : Data) (q : Order) (v : Held.Frame F) (w : ℕ)
    (a : Front.Drive F) :=
  if tag q = 0 then Work x d q else
  if tag q = 1 then Entry x d q else
  if tag q = 2 then Movable x d q v w a else
  axis q < sources x.1 (dir q)

def Effect (x : Book) (d : Data) (q : Order) (a : Front.Drive F) (y : State) (d' : Data) :=
  if tag q = 0 then y = swingNow x q ∧ d' = shift d q else
  if tag q = 1 then y = flipNow x q ∧ d' = changeAt x d q else
  if tag q = 2 then ∃ r k L, Moved x.1 a d.clocks d.keys x.2.1 r k ∧ y = stepNow x r ∧
    d' = tick a d r L ∧ load x.1 d' + k = load x.1 d
  else y.1 = x ∧ d' = d ∧ y.2.2.1 = d.price (dir q) (axis q)

theorem correct (b : Performs p c) (s : Agree x d) (l : Legal x d q v w a) :
    let y := serve p x q v
    ∃ d', Agree y.1 d' ∧ Effect x d q a y d' ∧
      used p x q v w + credit c w x.1 d' ≤ charge c w x.1 q + credit c w x.1 d := by
  dsimp only
  unfold serve Effect
  unfold Legal at l
  split_ifs at l ⊢
  · exact ⟨_,s.swing l,⟨rfl,rfl⟩,regular (by omega) (Nat.le_add_right _ _)⟩
  · exact ⟨_,s.flip l,⟨rfl,rfl⟩,regular (by omega) (change_load s.size (by assumption))⟩
  · obtain ⟨k,g,t⟩ := l.output s b
    obtain ⟨L,e,r⟩ := l.ok s g
    exact ⟨_,e,⟨_,k,L,g,rfl,rfl,r⟩,special (by assumption) r t⟩
  · exact ⟨d,s,⟨rfl,rfl,s.quote l⟩,regular (by assumption) (Nat.le_add_right _ _)⟩

theorem Effect.jump (e : Effect x d q a y d') (l : tag q = 2) :
    y.2.1 = delta a ∧ distinct y.2.2.2 ∧
    (∀ j i, (∃ b, listed y.2.2.2 (directed b j i)) ↔
      Touch x.1 (frontPrice a) (frontSpeed a) (delta a) j i) ∧
    y.2.2.2.1 + load x.1 d' ≤ load x.1 d := by
  simp only [Effect,l,show (2:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 1 by decide,↓reduceIte] at e
  obtain ⟨r,k,K,g,rfl,rfl,t⟩ := e
  refine ⟨g.correct,g.distinct,fun j i => ?_,?_⟩
  · rw [← g.correct];exact g.ties j i
  · exact (Nat.add_le_add_right g.short _).trans_eq ((Nat.add_comm ..).trans t)

/-! Admissibility depends on the logical scalar prices, speeds and remaining duration, not on the representation of the two clocks. Logical motion is by the independent full-scan width. -/
section
variable {b₀ : Initial} {ops : Mem Order} {board : Mem (Held.Frame F)} {ref : Mem (Front.Drive F)}

abbrev Status := Axis × Axis × ℕ
def view (d : Data) : Status := (d.price,d.speed,d.left)

def after (s : Status) (q : Order) (a : Front.Drive F) : Status :=
  if tag q = 0 then (s.1,retune s.2.1 (dir q) (interval q) (rate q),s.2.2) else
  if tag q = 1 then
    (s.1,retune s.2.1 (dir q) (axis q,axis q+1) (rate q),s.2.2) else
  if tag q = 2 then
    (flow (frontPrice a) (frontSpeed a) (delta a),frontSpeed a,s.2.2-delta a) else s

theorem Effect.after (e : Effect x d q a y d') :
    view d' = Relay.after (view d) q a := by
  unfold Effect at e
  unfold Relay.after
  split_ifs at e ⊢
  · rw [e.2];rfl
  · rw [e.2];rfl
  · obtain ⟨r,k,K,s,_,rfl,_⟩ := e
    simp only [view,tick,s.correct]
  · rw [e.2.1]

def shadow (p : Status) : Data := ⟨p.1,p.2.1,(fun _ => (0,0),fun _ => (0,0)),zeroKeys,p.2.2⟩
def Allowed (u : Plan) (s : Status) (q : Order) (v : Held.Frame F) (w : ℕ)
    (a : Front.Drive F) :=
  Legal (u,0,start u (shadow s).clocks) (shadow s) q v w a

theorem Allowed.real {s : Status} (e : Allowed u s q v w a)
    (l : x.1 = u) (r : view d = s) : Legal x d q v w a := by
  subst s u
  unfold Allowed Legal at e
  unfold Legal
  split_ifs at e ⊢
  · exact e
  · exact e
  · exact ⟨e.dims,e.prices,e.rates,e.supplied,e.left,e.parity,e.positive,e.board⟩
  · exact e

def model (b : Initial) (ops : Mem Order) (ref : Mem (Front.Drive F)) :=
  scan (view (fresh b)) (fun i s => after s (ops i) (ref i))

def Valid (b : Initial) (ops : Mem Order) (board : Mem (Held.Frame F))
    (ref : Mem (Front.Drive F)) (w n : ℕ) :=
  ∀ i < n, Allowed (boot b).1 (model b ops ref i) (ops i) (board i) w (ref i)

end

/-! Reduce the whole charge sum to three physical counts. A source boundary costs the width on the opposite side, so the rectangular dimensions are not symmetrized into a square. -/
def edges (ops : Mem Order) (b : Bool) (n : ℕ) :=
  ∑ i ∈ Finset.range n, if tag (ops i) = 1 ∧ dir (ops i) = b then 1 else 0

def span (u : Plan) (ops : Mem Order) (n : ℕ) :=
  n + (edges ops true n * width u true + edges ops false n * width u false)

def invoice (c w : ℕ) (u : Plan) (ops : Mem Order) (n : ℕ) :=
  (c+1) * span u ops n * tariff u w

theorem split_border (u : Plan) (q : Order) :
    border u q = (if tag q = 1 ∧ dir q = true then 1 else 0)*width u true +
      (if tag q = 1 ∧ dir q = false then 1 else 0)*width u false := by
  unfold border
  cases e : dir q <;> by_cases v : tag q = 1 <;> simp [v]

theorem invoice_eq {ops : Mem Order} :
    (∑ j ∈ Finset.range n, charge c w u (ops j)) = invoice c w u ops n := by
  simp only [charge,← sum_mul,← mul_sum,invoice,span,edges]
  simp only [split_border,sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one,
    ← sum_mul]

def area (u : Plan) := (rows u + 2)*(cols u + 2)

end NR53.Alarm.Relay
