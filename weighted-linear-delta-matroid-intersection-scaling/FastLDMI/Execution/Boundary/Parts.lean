import FastLDMI.Execution.Boundary.Replay

/-! # The local result and cost of every contiguous calculation segment -/

open LDMI
namespace FastLDMI.Boundary
open CallTree Global Tier Tier.Panel Numeric Numeric.Entry
noncomputable section

set_option synthInstance.maxSize 2400
set_option maxRecDepth 3600
set_option maxHeartbeats 380000

variable {A B K : Type} {m i : ℕ} [Field K] [DecidableEq K]
variable {p : Bank m i K}

variable {l : List Piece} {t : Stream m i K} {q : Pulse A}

theorem Block.local_result (b : Block p (.calc q) t) :
    ∃ x : Script p A, Expand p q x ∧ Same x q ∧ t = x.tape.map Op.instruction := by
  cases b with
  | unit h => cases h
  | localRun h => exact ⟨_,h,h.same,rfl⟩

theorem Replay.segment (h : Replay p l t) (e : Piece.calc q ∈ l) :
    ∃ x : Script p A, Expand p q x ∧ x.value = q.val ∧ elapsed p x.tape = q.time ∧
      ∃ a b, t = a ++ x.tape.map Op.instruction ++ b := by
  induction h with
  | nil => cases e
  | @cons r l s t b _ ih =>
    rcases List.mem_cons.mp e with he|he
    · subst r
      obtain ⟨x,k,v,rfl⟩ := b.local_result
      exact ⟨x,k,v.val,v.clock,[],t,rfl⟩
    obtain ⟨x,k,u,f,a,b,rfl⟩ := ih he
    refine ⟨x,k,u,f,s ++ a,b,?_⟩
    simp only [List.append_assoc]

abbrev Invocation (m i : ℕ) (K : Type) := Σ A : Type, Method m i K A

def child : Op m i K → Option (Invocation m i K)
  | .instruction (.method k) => some ⟨_,k⟩
  | _ => none

def elementary : Op m i K → Option (Simple ⊕ UnitOp)
  | .basic u => some (.inl u)
  | .instruction (.unit e) => some (.inr e)
  | _ => none

def subtime (p : Bank m i K) (t : Stream m i K) :=
  ((t.filterMap child).map fun x => (run p x.2).time).sum

theorem ledger (p : Bank m i K) (t : Stream m i K) :
    total p t = (t.filterMap elementary).length + subtime p t +
      ((t.filterMap call).map Job.ticks).sum := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    unfold total subtime at *
    cases e with
    | basic | service =>
      simp only [List.filterMap_cons,List.map_cons,List.sum_cons,child,
        elementary,List.length_cons,call,cost] at *
      omega
    | instruction k =>
      cases k <;> simp only [List.filterMap_cons,List.map_cons,List.sum_cons,child,
        elementary,List.length_cons,call,cost,ticks] at * <;> omega

end
end FastLDMI.Boundary
