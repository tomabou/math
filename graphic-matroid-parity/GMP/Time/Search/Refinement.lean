import GMP.Time.Search.Rounds

/-!
# Day-by-day simulation of the ordered HI model

The lower buffer is justified by first touches of original endpoints.
The upper buffer is justified by directed propagation and the two local
partitions. There is no assumption that a dispatcher finds the next
active key. That fact follows from the storage and contact properties.
-/

namespace GMP.Search.Ordered

open UMP.HI

namespace Device

@[simp] theorem state_decode {Q V : Type} (z : Marked Q V) :
    (decode z).state = z.1 := by
  unfold decode
  split <;> rfl

end Device

namespace Rounds

variable {Q X Y V S : Type} (E : Rounds Q X Y V) (m : Model S V) (P : S → Prop)

structure Realization where
  view : Q → S
  before : ℕ → Q → Prop
  lower : ℕ → Q → Prop
  upper : ℕ → Q → Prop
  law : m.Law P
  enter : ∀ ⦃k q⦄, before k q → m.Ready P k (view q) →
    view (E.enter (k,q)).1 = view q ∧ lower k (E.enter (k,q)).1
  bridge : ∀ ⦃k q⦄, lower k q → m.Grown P k (view q) →
    view (E.bridge q).1 = view q ∧ upper k (E.bridge q).1
  advance : ∀ ⦃k q⦄, upper k q → m.Ready P (k+1) (view q) → before (k+1) q
  lowerStore : ∀ k, E.lower.Storage (Ordered.grow m P k) view (lower k)
  upperStore : ∀ k, E.upper.Storage (Ordered.join m P k) view (upper k)
  discovery : ∀ ⦃k q⦄, lower k q → m.Ready P k (view q) →
    Nonempty (Grow.Window m (view q) k (pending (E.lower.drain q).1))
  contact : ∀ ⦃k q⦄, upper k q → m.Grown P k (view q) →
    ∃ A : Contacts ℕ, Represents m (view q) A ∧
      Nonempty (Window A k (pending (E.upper.drain q).1))

def lowerStep (k : ℕ) (q : Q) := E.lower.run (m.width*m.inputs+1,(E.enter (k,q)).1)
def upperStep (k : ℕ) (q : Q) := E.upper.run ((k+1)*(m.width*m.width)+1,(E.bridge q).1)

theorem grow_eq (k : ℕ) (q : Q) :
    E.grow ((k,m.width,m.inputs),q) =
    (((k,m.width,m.inputs),(E.lowerStep m k q).1),
      (E.enter (k,q)).2 + (E.lowerStep m k q).2 + 8) := by
  simp only [grow,lowerStart,lowerCall,Cost.keep,Cost.bind,lowerFuel_eq,lowerStep,
    Prod.mk.injEq,true_and]
  omega

theorem join_eq (k : ℕ) (q : Q) :
    E.join ((k,m.width,m.inputs),q) =
    ((E.upperStep m k q).1,(E.bridge q).2 + (E.upperStep m k q).2 + 14) := by
  simp only [join,upperStart,Cost.keep,Cost.bind,upperFuel_eq,upperStep,Prod.mk.injEq,true_and]
  omega

theorem return_eq {k : ℕ} {q : Q} (hit : (E.lowerStep m k q).1.2.1 = true) :
    E.round ((k,m.width,m.inputs),q) =
    ((E.lowerStep m k q).1,(E.enter (k,q)).2 + (E.lowerStep m k q).2 + 10) := by
  simp only [round,E.grow_eq m,finish,Cost.bind,Cost.branch,Cost.ret,hit,ite_true]

theorem continue_eq {k : ℕ} {q : Q} (done : (E.lowerStep m k q).1.2.1 = false) :
    let t := (E.lowerStep m k q).1.1
    E.round ((k,m.width,m.inputs),q) =
    ((E.upperStep m k t).1,(E.enter (k,q)).2 + (E.lowerStep m k q).2 +
      (E.bridge t).2 + (E.upperStep m k t).2 + 24) := by
  simp only [round,E.grow_eq m,finish,Cost.bind,Cost.branch,Cost.ret,done,Bool.false_eq_true,
    ite_false,E.join_eq m,Prod.mk.injEq,true_and]
  omega

namespace Realization

variable {E m P} (R : Realization E m P) {k : ℕ} {q : Q}

theorem lowerCover (k : ℕ) : E.lower.Covers (Ordered.grow m P k) R.view (R.lower k) := by
  intro q h r
  obtain ⟨W⟩ := R.discovery h r
  exact W.offered r

theorem upperCover (k : ℕ) : E.upper.Covers (Ordered.join m P k) R.view (R.upper k) := by
  intro q h r z first
  obtain ⟨_,rep,⟨W⟩⟩ := R.contact h r
  exact W.listed rep r first

theorem lowerStep_spec (ok : R.before k q) (r : m.Ready P k (R.view q)) :
    let z := (E.lowerStep m k q).1
    observe R.view (Device.decode z) = m.lower k (R.view q) ∧ R.lower k z.1 := by
  obtain ⟨same,valid⟩ := R.enter ok r
  have start : m.Ready P k (R.view (E.enter (k,q)).1) := same.symm ▸ r
  have h := (R.lowerStore k).scan_eq (grow_law R.law k) (R.lowerCover k)
    (fuel := m.width*m.inputs+1) (by simp [Ordered.grow]) valid start
  rw [Device.state_decode,grow_scan,same] at h
  exact h

theorem upperStep_spec (ok : R.lower k q) (r : m.Grown P k (R.view q)) :
    let z := (E.upperStep m k q).1
    observe R.view (Device.decode z) = m.upper k (R.view q) ∧ R.upper k z.1 := by
  obtain ⟨same,valid⟩ := R.bridge ok r
  have start : m.Grown P k (R.view (E.bridge q).1) := same.symm ▸ r
  have h := (R.upperStore k).scan_eq (join_law R.law k) (R.upperCover k)
    (fuel := (k+1)*(m.width*m.width)+1) (by simp [Ordered.join]) valid start
  rw [Device.state_decode,join_scan,same] at h
  exact h


theorem grown (ok : R.before k q) (r : m.Ready P k (R.view q))
    (done : (E.lowerStep m k q).1.2.1 = false) :
    m.Grown P k (R.view (E.lowerStep m k q).1.1) := by
  have h := R.law.lower_spec r
  simp only [← (R.lowerStep_spec ok r).1,Device.decode,done,Bool.false_eq_true,ite_false] at h
  exact h

theorem round_spec (ok : R.before k q) (r : m.Ready P k (R.view q)) :
    let z := (E.round ((k,m.width,m.inputs),q)).1
    observe R.view (Device.decode z) = m.round k (R.view q) ∧
      (z.2.1 = false → R.before (k+1) z.1 ∧ m.Ready P (k+1) (R.view z.1)) := by
  obtain ⟨lower,valid⟩ := R.lowerStep_spec ok r
  cases done : (E.lowerStep m k q).1.2.1 with
  | true =>
    simp only [E.return_eq m done,Model.round,← lower,Device.decode,done,ite_true,
      observe,Result.next,Bool.true_eq_false,false_implies,and_self]
  | false =>
    have g := R.grown ok r done
    obtain ⟨upper,valid'⟩ := R.upperStep_spec valid g
    rw [E.continue_eq m done]
    refine ⟨?_,?_⟩
    · simp only [Device.decode,done,Bool.false_eq_true,ite_false,observe] at lower
      rw [Model.round,← lower]
      exact upper
    intro h
    have ready := R.law.upper_spec g
    change (E.upperStep m k (E.lowerStep m k q).1.1).1.2.1 = false at h
    simp only [← upper,Device.decode,h,Bool.false_eq_true,ite_false] at ready
    exact ⟨R.advance valid' ready,ready⟩

end Realization
end Rounds
end GMP.Search.Ordered
