import FastLDMI.Audit.Outside.Chain

/-!
# Soundness in the reverse direction

A proof observation of an event records the precise time spent on that
event, using the actual length of its note list. It is not an input to
the machine. The control transcript fixes both output and elapsed time.
-/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware.Once
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I K D P Q : Type} [LinearOrder I] [Field K]
    {α : Cable I P} {β : Cable I Q} {u : Chip I K α β}
    {M : Station.Inbox I K}


theorem attach_spec {A : Type} (t l : List A) :
    (attach t l).value = l ++ t ∧ (attach t l).cost = (attach [] l).cost := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons x l ih =>
    simp only [attach,ih.1,ih.2,List.cons_append,and_self]

def observe (u : Chip I K α β) (M : Station.Inbox I K)
    (e : StageEvent I α.Wire β.Wire u.State) :=
  u.eventFee M e - Flow.watchPrice + (attach [] (u.note M e)).cost

def clock (u : Chip I K α β) (M : Station.Inbox I K)
    (es : List (StageEvent I α.Wire β.Wire u.State)) (t : Option u.State) :=
  (es.map (observe u M)).sum + u.lastFee M t

variable {s : u.State} {xs : List α.Wire} {ys : List β.Wire}
    {z : Result (List u.Note)} {win : Bool}

theorem Line.recover (h : Line u M s xs ys win z) :
    ∃ b es t, Log (u.driver M) s xs ys win b es t ∧
      z.value = es.flatMap (u.note M) ∧ z.cost = clock u M es t := by
  induction h with
  | @wait s d a h =>
    have p : u.driver M s = .need (fun x => (u.take M s x).value.1) := by
      simp only [Chip.driver,materialize,h]
    refine ⟨_,_,_,.wait p,rfl,?_⟩
    simp only [clock,Chip.lastFee,Chip.pollFee,h,List.map_nil,List.sum_nil,zero_add]
  | @receive s t x xs ys w d l a b r h g v ih =>
    have p : u.driver M s = .need (fun x => (u.take M s x).value.1) := by
      simp only [Chip.driver,materialize,h]
    obtain ⟨f,es,o,m,a₁,a₂⟩ := ih
    have q : (u.take M s x).value.1 = t := by rw [g]
    refine ⟨_,_,_,.receive p (q.symm ▸ m),?_,?_⟩
    · simp only [store,(attach_spec _ l).1,List.flatMap_cons,a₁,Chip.note,g]
    simp only [store,(attach_spec r.value l).2,clock,List.map_cons,List.sum_cons,observe,
      input_fee p,Chip.note,g,h,Nat.add_sub_cancel] at a₂ ⊢
    omega
  | @send s t e xs ys w l a r h v ih =>
    have p : u.driver M s = .give e t := by simp only [Chip.driver,materialize,h]
    obtain ⟨f,es,o,m,a₁,a₂⟩ := ih
    rw [optPush_eq]
    refine ⟨_,_,_,.send p m,?_,?_⟩
    · simp only [store,(attach_spec _ l).1,List.flatMap_cons,a₁,Chip.note,h]
    simp only [store,(attach_spec r.value l).2,clock,List.map_cons,List.sum_cons,observe,
      output_fee p,Chip.note,h,Nat.add_sub_cancel] at a₂ ⊢
    omega
  | @hit s t e y l a h g =>
    have p : u.driver M s = .give e t := by simp only [Chip.driver,materialize,h]
    refine ⟨_,_,_,.hit p g,?_,?_⟩
    · simp only [store,(attach_spec [] l).1,List.flatMap_cons,List.flatMap_nil,Chip.note,h]
    simp only [store,clock,List.map_cons,List.sum_cons,observe,output_fee p,Chip.note,h,
      Nat.add_sub_cancel,Chip.lastFee,List.map_nil,List.sum_nil,Nat.add_zero]

def time (M : Station.Inbox I K) :
    {P : Type} → {α : Cable I P} → (r : Rig I K D α) → Sheet (r.tower M) → ℕ
  | _,_,.finish,_ => offload
  | _,_,.layer u _ t,h => prepareStage + clock u M h.1.1 h.1.2 + time M t h.2

variable {r : Rig I K D α} {x : r.State} {v w : Result r.Reports}

theorem Run.recover (h : Run M r x xs win v) :
    ∃ b s, Scalar.Causal (r.tower M) x xs win b s ∧
      v.value = r.collect M s ∧ v.cost = time M r s := by
  induction h with
  | cold => exact ⟨_,(),EndTrace.cold,rfl,rfl⟩
  | hot => exact ⟨_,(),EndTrace.hot,rfl,rfl⟩
  | layer h _ ih =>
    obtain ⟨a,e,l,p,y,t⟩ := h.recover
    obtain ⟨b,s,q,z,m⟩ := ih
    refine ⟨a.join b,((e,l),s),⟨_,_,_,p,q,rfl⟩,Prod.ext y z,?_⟩
    exact congrArg₂ Nat.add (congrArg (prepareStage+·) t) m

variable [Fintype I]

theorem Run.unique (h : Run M r x xs win v) (g : Run M r x xs win w) : v = w := by
  obtain ⟨_,_,p,y,t⟩ := h.recover
  obtain ⟨_,_,q,z,m⟩ := g.recover
  cases (p.unique q (.id ..)).2.2
  exact congrArg₂ MM.Result.mk (y.trans z.symm) (t.trans m.symm)

theorem Run.charged (h : Run M r x xs win v) (b : Brief r)
    (g : r.Plays M x xs win w) : v.value = w.value ∧ v.cost ≤ w.cost := by
  obtain ⟨q,d,y,t⟩ := plays b g
  rw [h.unique d]
  exact ⟨y,t⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware.Once
