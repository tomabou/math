import FastLDMI.Blocking.Pipe.Scalar.Prepped

/-! # An arbitrary-initial-memory account of the paid setup of the inverse map

The writes of `clearFrom` and `install` are at explicit single addresses.
Their result and the clock of `Slot.seed` do not depend on any old cell,
or on the evaluability of the preimage specification. -/

namespace FastLDMI.Audit.ChoiceErase
open Blocking.Route.Pipe Blocking.Route.Pipe.Memo Blocking.Route.Pipe.Memo.Conveyor
  Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open Control
noncomputable section
variable {I X K : Type} [LinearOrder X] [Field K]

def clearFrom (old : X → Slot I X K) : List X → MM.Result (X → Slot I X K)
  | [] => ⟨old,test1+store1+produce 1⟩
  | a::xs =>
    let t := clearFrom old xs
    ⟨Function.update t.value a (Slot.blank a),readNode 2+callWith 1+t.cost+
      fields 7+storeFields 7+produce 1⟩

theorem clearFrom_writes (old : X → Slot I X K) (xs : List X) (a : X) :
    (clearFrom old xs).value a = if a ∈ xs then Slot.blank a else old a := by
  induction xs with
  | nil => simp [clearFrom]
  | cons b xs ih =>
    by_cases e : a = b
    · subst b
      simp [clearFrom]
    simp only [clearFrom,Function.update_of_ne e,List.mem_cons,e,false_or,ih]

theorem clearFrom_cost (old : X → Slot I X K) (xs : List X) :
    (clearFrom old xs).cost = (Slot.clear (I:=I) (K:=K) xs).cost := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp only [clearFrom,Slot.clear,ih]

theorem self_clear (xs : List X) :
    (Slot.clear (I:=I) (K:=K) xs).value = Slot.blank := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    funext a
    by_cases e : a = b
    · subst b; simp [Slot.clear]
    simp only [Slot.clear,Function.update_of_ne e,ih]

theorem full_clear (old : X → Slot I X K) (xs : List X) (all : ∀ a : X, a ∈ xs) :
    clearFrom old xs = Slot.clear xs := by
  have h : (clearFrom old xs).value = (Slot.clear (I:=I) (K:=K) xs).value := by
    funext a
    rw [clearFrom_writes,if_pos (all a),self_clear]
  have t := clearFrom_cost old xs
  exact congrArg₂ MM.Result.mk h t

variable [LinearOrder I] (w : Zone I X K)

def scatterFrom (old : X → Slot I X K) :=
  let m := clearFrom old w.dex.indices
  let t := Slot.install w m.value w.dia.indices
  MM.Result.mk t.value (fetch1+callWith 1+m.cost+fetch1+callWith 3+t.cost+produce 1)

/-- No need for a pre-initialized table, also for a malformed address map.
This assertion includes both the returned array and the entire charged time. -/
theorem scatter_exact (old : X → Slot I X K) : scatterFrom w old = Slot.seed w := by
  unfold scatterFrom
  rw [full_clear old w.dex.indices w.dex.contains]
  rfl

variable [Fintype I] [Fintype X] [DecidableEq K]

theorem scatter_cost (old : X → Slot I X K) : (scatterFrom w old).cost ≤ w.size*50 := by
  rw [scatter_exact]
  exact Slot.seed_cost w

/-- The cold field is a complete inverse array at all addresses, using legal
injectivity of the compiled ordinary-row map. -/
theorem scatter_inverse (o : Function.Injective w.plan.ord) (old : X → Slot I X K)
    (a : X) (i : I) :
    ((scatterFrom w old).value a).cold = some i ↔ w.plan.ord i = a := by
  rw [scatter_exact]
  by_cases e : ∃ j, w.plan.ord j = a
  · obtain ⟨j,rfl⟩ := e
    rw [Slot.on_row w o]
    change some j = some i ↔ _
    rw [Option.some.injEq,o.eq_iff]
    exact eq_comm
  rw [Slot.off_row w o a e]
  exact iff_of_false (by simp [Slot.blank]) (fun h => e ⟨i,h⟩)

end
end FastLDMI.Audit.ChoiceErase
