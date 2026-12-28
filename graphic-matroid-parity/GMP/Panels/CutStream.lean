import GMP.Panels.CutRequest

/-!
# Applying the R1 rule to every newly open terminal

The second pass reads the same buffer as the ledger pass. Metadata
are unchanged, so each request is known from the initial book.
-/

namespace GMP.Panels.Cuts

open GMP.Cost GMP.Shell Colors Dispatch Stack Commit

variable {S : Type} {n j len h : ℕ} (q : Directory S)

abbrev StackState (S : Type) := Buffer × Hand S

def inspectOne (z : ℕ × StackState S) : Run (StackState S) :=
  Cost.bind (arrival (z.2.1,z.1)) fun x =>
  frame (check q) (z.2.1,z.2.2,x)

def refresh (z : ℕ × StackState S) : Run (StackState S) :=
  Cost.bind (Cost.add z.1 1) fun count =>
  Cost.bind (Cost.mul 2 count) fun limit =>
  Commit.bounded (inspectOne q) (limit,z.2)

theorem inspectOne_checked : Checked Bit (inspectOne q) := by
  certify_cost [arrival_expr,Checked.frame (W := Buffer) (check_checked q)]

theorem refresh_checked : Checked Bit (refresh q) := by
  certify_cost [Commit.bounded_checked (inspectOne_checked q)]

def stream (len i : ℕ) (a : Buffer) (w : Tally) (z : Agenda S) :=
  loopFrom (fun i s => inspectOne q (i,s)) len i (a,w,z)

variable {q} {a : Buffer} {w : Tally} {b : Book}
  {C : Catalog q n} {F : Forest} {G : Scheme F} {f : Map n}
  {D D' : Dates} {u : Mark n} {z : Agenda S} {x : Fin n}
  {xs : List (Fin n)} {s : Positions (Fin n)}

def ScheduleOK (G : Scheme F) (w : Tally) (b : Book) :
    Dates → List (Fin n) → Dates → Prop
  | D, [], D' => D = D'
  | D, x::xs, D' =>
    let c := signal w (b.info x.val) x.val
    Accepts F G D c ∧ ScheduleOK G w b (effect D c) xs D'

theorem ScheduleOK.same {c : Book} (plan : ScheduleOK G w b D xs D')
    (e : c.1 = b.1) : ScheduleOK G w c D xs D' := by
  induction xs generalizing D with
  | nil => exact plan
  | cons x xs ih =>
    rw [ScheduleOK] at plan ⊢
    simp only [Book.info,e]
    exact ⟨plan.1,ih plan.2⟩

theorem stream_step (q : Directory S) (len : ℕ) (a : Buffer) (w : Tally) (z : Agenda S)
    (read : arrival (a,j) = (x.val,8)) :
    let t := check q ((w,z),x.val)
    let r := stream q len (j+1) a t.1.1 t.1.2
    stream q (len+1) j a w z = (r.1,t.2+11+r.2) := by
  simp only [stream,loopFrom,inspectOne,Cost.bind,read,frame,Prod.mk.eta,Prod.mk.injEq,true_and]
  omega

structure Applied (C : Catalog q n) (G : Scheme F) (f : Map n) (a : Buffer) (w : Tally)
    (u : Mark n) (z : Agenda S) (D' : Dates) (t : Run (StackState S)) (cap : ℕ) : Prop where
  same : t.1.1 = a ∧ t.1.2.1 = w
  final : ∃ v, StateOK C G f D' v t.1.2.2 ∧ Effect C F f u v z.2 t.1.2.2.2 ∧
    t.2 + escrow C G D' v t.1.2.2 ≤ cap

theorem StateOK.stream (ok : StateOK C G f D u z) (read : Queued a j xs)
    (plan : ScheduleOK G w z.2.2.2.1 D xs D') :
    Applied C G f a w u z D' (Cuts.stream q xs.length j a w z)
      (escrow C G D u z + 68*xs.length + 1) := by
  induction xs generalizing z D u j with
  | nil =>
    rw [ScheduleOK] at plan
    subst D'
    exact ⟨⟨rfl,rfl⟩,u,ok,ok.ready.refl,by simp [Cuts.stream,loopFrom,add_comm]⟩
  | cons x xs ih =>
    rw [ScheduleOK] at plan
    obtain ⟨stable,v,good,first,pay⟩ := ok.check plan.1
    have next := ih good read.tail (plan.2.same first.removed.layout)
    obtain ⟨same,t,done,last,cost⟩ := next
    rw [List.length_cons,stream_step q xs.length a w z read.head]
    simp only [stable]
    refine ⟨same,t,done,first.trans last,?_⟩
    rw [Nat.mul_succ]
    dsimp only
    omega

theorem refresh_spec (ok : StateOK C G f D u z) (read : Holds a s h)
    (plan : ScheduleOK G w z.2.2.2.1 D (sequenceOf s h) D') :
    Applied C G f a w u z D' (refresh q (h,a,w,z)) (escrow C G D u z + 136*(h+1) + 5) := by
  have r := ok.stream read.queued plan
  rw [show (sequenceOf s h).length = 2*(h+1) by simp [sequenceOf]] at r
  obtain ⟨same,v,good,eff,pay⟩ := r
  refine ⟨same,v,good,eff,?_⟩
  simp only [refresh,Cost.bind,Cost.add,Cost.mul,Commit.bounded,Cost.loop,stream] at pay ⊢
  omega

end GMP.Panels.Cuts
