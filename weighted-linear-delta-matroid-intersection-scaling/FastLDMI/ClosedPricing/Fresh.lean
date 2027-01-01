import FastLDMI.ClosedActions.Call
import FastLDMI.Tier.Readings.Price

/-! In the contact call the intermediate working tuple goes straight into the next operation. Publish a fresh store and a fresh working tuple only at the end. -/

namespace FastLDMI.ClosedPricing
open LDMI Gliding Arbor Tier
open scoped Matrix
noncomputable section

variable {V T I K : Type}
variable [DecidableEq V] [Field K]

/-- While filling the new matrix keep the extra matrix in a temporary slot.
Read the old B before the call, recover the extra handle on return. -/
def beforeFill : List Steps.Event := [.jump,.store,.load,.jump]
def afterFill : List Steps.Event := [.jump,.load]

/-- Read the three unchanged fields. Write all four fields of the new
store and all three of the returned tuple into fresh records. -/
def fresh (x : Store V K) (Y X E : Matrix V V K) : Steps.Evaluation (Tiny.Work V K) :=
  ⟨⟨⟨⟨x.m,x.q,Y⟩,x.nodes⟩,X,E⟩,
    [.load,.load,.load,.allocate,.store,.store,.store,.store,
      .allocate,.store,.store,.store,.jump]⟩

def fused (v : Axis V) (β : MM.Bank) (g k : V → V)
    (w : Tiny.Work V K) (o : ClosedActions.PairResult V K) :
    MM.Result (Tiny.Work V K) :=
  let s := ClosedActions.prepare w o
  let a := ClosedActions.rotate v β s.value.2.1 s.value.2.2.1
  let h := ClosedActions.applyPair v β s.value.2.1 s.value.2.2.2
  let Y := Pulse.fill v v (WeakPrice.combineCell v g k a.value s.value.1.B)
  let z := fresh s.value.1 Y.val a.value h.value
  ⟨z.value,s.events.length+a.cost+ClosedActions.switch.length+h.cost+
    beforeFill.length+Y.time+afterFill.length+z.events.length⟩

theorem fused_cost (v : Axis V) (β : MM.Bank) (g k : V → V)
    (w : Tiny.Work V K) (o : ClosedActions.PairResult V K) :
    let a := ClosedActions.rotate v β o.2 w.links
    let h := ClosedActions.applyPair v β o.2 w.extra
    let Y := Pulse.fill v v (WeakPrice.combineCell v g k a.value o.1.B)
    (fused v β g k w o).cost = 26 + a.cost + h.cost + Y.time := by
  simp only [fused,ClosedActions.prepare,ClosedActions.switch,beforeFill,afterFill,
    fresh,List.length_cons,List.length_nil]
  omega

theorem fused_eq (v : Axis V) (β : MM.Bank) (g k : V → V)
    (w : Tiny.Work V K) (o : ClosedActions.PairResult V K) :
    fused v β g k w o = ClosedActions.bill (do
      let y ← WeakPrice.update v w (ClosedActions.pairResult v β o)
      WeakPrice.combine v g k y) := by
  simp only [fused,ClosedActions.prepare,ClosedActions.switch,beforeFill,afterFill,
    fresh,List.length_cons,List.length_nil,ClosedActions.rotate_eq,
    ClosedActions.applyPair_eq,ClosedCapsule.paid,ClosedActions.bill,
    WeakPrice.update,WeakPrice.combine,Pulse.bind_time,Pulse.bind_val,
    Pulse.fst,Pulse.snd,Pulse.ref_val,Pulse.ref_time,ClosedActions.pairResult,Tiny.setB]
  congr 1
  omega

end
end FastLDMI.ClosedPricing

/-! Fuse the production and consumption of the three returned registers. The equations are equalities of the full clocked pulse. -/

namespace FastLDMI.ClosedPricing
open LDMI Gliding Arbor Tier
open scoped Matrix
noncomputable section

variable {V T I K : Type}
variable [DecidableEq V] [Field K] [DecidableEq K]

theorem bind_assoc {A B C : Type} (p : Pulse A) (f : A → Pulse B) (g : B → Pulse C) :
    ((p >>= f) >>= g) = (p >>= fun a => f a >>= g) := by
  apply ClosedActions.bill_injective
  simp only [ClosedActions.bill,Pulse.bind_val,Pulse.bind_time,Nat.add_assoc]

def contactCall (β : MM.Bank) (v : Axis V) (w : Tiny.Work V K)
    (σ : V → V) (owner : V → Option V) (g k h : V → V)
    (p : V → ℤ) (F : Matrix V V K) (b : ℕ) :=
  ClosedActions.enter (Pulse.ref w.output) fun x =>
  ClosedActions.next (ClosedActions.perform β v x σ owner h p F b) (fused v β g k w)

theorem contactCall_eq (β : MM.Bank) (v : Axis V) (w : Tiny.Work V K)
    (σ : V → V) (owner : V → Option V) (g k h : V → V)
    (p : V → ℤ) (F : Matrix V V K) (b : ℕ) :
    contactCall β v w σ owner g k h p F b = (do
      let y ← WeakPrice.call (Gliding.Weak.program β) v w σ owner h p F b
      WeakPrice.combine v g k y) := by
  apply ClosedActions.bill_injective
  unfold contactCall WeakPrice.call
  rw [bind_assoc]
  apply ClosedActions.enter_eq
  intro x
  rw [bind_assoc]
  apply ClosedActions.next_eq (ClosedActions.pairResult v β)
  · exact ClosedActions.perform_eq ..
  intro o
  exact fused_eq ..

end
end FastLDMI.ClosedPricing
