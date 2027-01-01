import FastLDMI.ClosedActions.Perform

/-! Fixed local transfers for the two calls and the three result fields. The tuple in prepare models four registers. -/

namespace FastLDMI.ClosedActions
open LDMI Gliding Arbor ClosedCapsule
open scoped Matrix
noncomputable section

variable {V T I W K : Type}
variable [DecidableEq V] [Field K] {b : ℕ}

def prepare (w : Tier.Tiny.Work V K) (o : PairResult V K) :
    Steps.Evaluation (Store V K × Pair V K × Square V K × Square V K) :=
  ⟨(o.1,o.2,w.links,w.extra),[.load,.load,.load,.load,.jump]⟩

def switch : List Steps.Event := [.jump,.jump]

def install (x : Store V K) (B H : Square V K) : Steps.Evaluation (Tier.Tiny.Work V K) :=
  ⟨⟨x,B,H⟩,[.jump,.allocate,.store,.store,.store,.jump]⟩

def update (v : Axis V) (β : MM.Bank) (w : Tier.Tiny.Work V K)
    (o : PairResult V K) : MM.Result (Tier.Tiny.Work V K) :=
  let s := prepare w o
  let b := rotate v β s.value.2.1 s.value.2.2.1
  let h := applyPair v β s.value.2.1 s.value.2.2.2
  let u := install s.value.1 b.value h.value
  ⟨u.value,s.events.length+b.cost+switch.length+h.cost+u.events.length⟩

theorem update_cost (v : Axis V) (β : MM.Bank) (w : Tier.Tiny.Work V K)
    (o : PairResult V K) :
    (update v β w o).cost = 13 + (rotate v β o.2 w.links).cost +
      (applyPair v β o.2 w.extra).cost := by
  change 5 + (rotate v β o.2 w.links).cost + 2 + (applyPair v β o.2 w.extra).cost + 6 = _
  omega

theorem update_eq (v : Axis V) (β : MM.Bank) (w : Tier.Tiny.Work V K)
    (o : PairResult V K) :
    update v β w o = bill (Tier.WeakPrice.update v w (pairResult v β o)) := by
  simp only [update,prepare,install,switch,List.length_cons,List.length_nil,rotate_eq,
    applyPair_eq,bill,Tier.WeakPrice.update,Pulse.bind_val,Pulse.bind_time,
    Pulse.fst,Pulse.snd,Pulse.ref_val,Pulse.ref_time,pairResult,paid]
  congr 1
  omega

end
end FastLDMI.ClosedActions

/-! The operation invoked by restoration and contact. Invocation and reading the output field each take one tick. -/

namespace FastLDMI.ClosedActions
open LDMI Gliding Arbor ClosedCapsule
open scoped Matrix
noncomputable section

variable {V T I W K : Type}
variable [DecidableEq V] [Field K] {b : ℕ}
variable [DecidableEq K]

def enter {A B : Type} (p : Pulse A) (k : A → MM.Result B) : Pulse B :=
  let a := k p.val
  Pulse.invoke (MM.Result.mk a.value (p.time+a.cost))

theorem enter_eq {A B : Type} (p : Pulse A) (k : A → MM.Result B) (f : A → Pulse B)
    (h : ∀ a, interpret id (k a) = bill (f a)) :
    bill (enter p k) = bill (p >>= f) := by
  change ⟨(k p.val).value,1+(p.time+(k p.val).cost)⟩ =
    MM.Result.mk (f p.val).val (p.time+1+(f p.val).time)
  rw [Nat.add_left_comm]
  rw [← Nat.add_assoc]
  exact congrArg (fun z : MM.Result B => MM.Result.mk z.value (p.time+1+z.cost)) (h p.val)

def call (β : MM.Bank) (v : Axis V) (w : Tier.Tiny.Work V K) (mate : V → V)
    (owner : V → Option V) (g : V → V) (p : V → ℤ) (F : Square V K) (b : ℕ) :
    Pulse (Tier.Tiny.Work V K) :=
  enter (Pulse.ref w.output) fun x =>
  next (perform β v x mate owner g p F b) (update v β w)

theorem request_eq (β : MM.Bank) (v : Axis V) (w : Tier.Tiny.Work V K) (mate : V → V)
    (owner : V → Option V) (g : V → V) (p : V → ℤ) (F : Square V K) (b : ℕ) :
    bill (call β v w mate owner g p F b) =
      bill (Tier.WeakPrice.call (Gliding.Weak.program β) v w mate owner g p F b) := by
  unfold call Tier.WeakPrice.call
  apply enter_eq
  intro x
  apply next_eq (pairResult v β)
  · exact perform_eq ..
  intro o
  exact update_eq ..

theorem bill_injective {A : Type} {p q : Pulse A} (e : bill p = bill q) : p = q := by
  cases p
  cases q
  simp only [bill,MM.Result.mk.injEq] at e
  obtain ⟨rfl,rfl⟩ := e
  rfl

theorem call_eq (β : MM.Bank) (v : Axis V) (w : Tier.Tiny.Work V K) (mate : V → V)
    (owner : V → Option V) (g : V → V) (p : V → ℤ) (F : Square V K) (b : ℕ) :
    call β v w mate owner g p F b =
      Tier.WeakPrice.call (Gliding.Weak.program β) v w mate owner g p F b :=
  bill_injective (request_eq ..)

end
end FastLDMI.ClosedActions
