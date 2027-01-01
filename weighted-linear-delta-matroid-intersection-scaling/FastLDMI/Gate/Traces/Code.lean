import FastLDMI.Gate.Traces.Costs

/-! # A partial execution and its ordered log -/
open Matrix LDMI
namespace FastLDMI.Gate.Traces
open Global Global.Finder Polar Bundle Arms Arbor Small Redo
open Platter.Concrete (Settings)
open Gate.View (Flow)
noncomputable section
set_option synthInstance.maxSize 2400
set_option maxRecDepth 3600
set_option maxHeartbeats 380000
set_option linter.unusedSectionVars false

variable {V K A B : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    {d : Settings V K}

/-- The clock is computed from the items. It is not an additional
input to the log relation. Dropping the log recovers the original flow. -/
structure Code (d : Settings V K) (A : Type) where
  flow : Flow A
  emits : A → Log V K → Prop
  sound : ∀ {x l}, emits x l → flow.run x (bill d l) ∧ Valid d l
  full : ∀ {x t}, flow.run x t → ∃ l, emits x l
  det : ∀ {x l y r}, emits x l → emits y r → x = y ∧ l = r

namespace Code
theorem bidirectional (p : Code d A) (x : A) (t : ℕ) :
    p.flow.run x t ↔ ∃! l, p.emits x l ∧ bill d l = t := by
  constructor
  · intro h
    obtain ⟨l,w⟩ := p.full h
    have a := p.flow.agrees (p.sound w).1
    exact ⟨l,⟨w,a.2.symm.trans (p.flow.agrees h).2⟩,fun r b => (p.det b.1 w).2⟩
  · rintro ⟨l,⟨w,rfl⟩,_⟩
    exact (p.sound w).1

def op (d : Settings V K) (a : Op V K A) : Code d A where
  flow := Flow.atom (a.eval d)
  emits x l := x = (a.eval d).val ∧ l = [.op a]
  sound := by
    rintro _ _ ⟨rfl,rfl⟩
    refine ⟨⟨rfl,?_⟩,?_⟩
    · simp only [bill,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        Item.ticks,Nat.add_zero]
    · intro x h
      exact (List.not_mem_nil h).elim
  full := by
    rintro x t ⟨e,_⟩
    exact ⟨_,e.symm,rfl⟩
  det := by
    rintro _ _ _ _ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩

def link (a : Code d A) (k : A → Code d B) : Code d B where
  flow := a.flow >>= fun x => (k x).flow
  emits y l := ∃ x p q, a.emits x p ∧ (k x).emits y q ∧ l = p ++ .control .next :: q
  sound := by
    rintro y _ ⟨x,p,q,u,v,rfl⟩
    obtain ⟨ra,ca⟩ := a.sound u
    obtain ⟨rk,ck⟩ := (k x).sound v
    refine ⟨⟨x,_,_,ra,rk,?_⟩,ca.append (ck.cons _)⟩
    rw [bill_append,bill_cons,Control.ticks,Nat.add_assoc]
  full := by
    rintro y _ ⟨x,i,j,u,v,_⟩
    obtain ⟨p,a₀⟩ := a.full u
    obtain ⟨q,b₀⟩ := (k x).full v
    exact ⟨_,x,p,q,a₀,b₀,rfl⟩
  det := by
    rintro y _ y' _ ⟨x,p,q,u,v,rfl⟩ ⟨x',p',q',u',v',rfl⟩
    obtain ⟨rfl,rfl⟩ := a.det u u'
    obtain ⟨rfl,rfl⟩ := (k x).det v v'
    exact ⟨rfl,rfl⟩

instance (d : Settings V K) : Bind (Code d) := ⟨link⟩

end Code

end
end FastLDMI.Gate.Traces
