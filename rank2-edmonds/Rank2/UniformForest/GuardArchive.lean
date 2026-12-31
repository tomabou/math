import Rank2.UniformForest.GuardMarks
set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}

open Queue
open scoped Classical

namespace Protect
variable {D : Support m} {i j : Fin m} {z : Fin m → Fin 2}
    {l : Layout Y} {o : Ref Y}

open Ports
variable {a₀ : Archive Y}

open Circuit.Duo UniformDense

@[macro_inline] def rules (v : Annex a₀) (q : Ledger a₀) : Travel.Rules m p :=
  (List.finRange m).flatMap (firstAt v.layout v.early) ++
    q.routes.flatMap (atArrow (a₀:=a₀) v.layout v.middle)

theorem rules_eq (v : Annex a₀) (q : Ledger a₀) :
    rules v q = a₀.guards := by
  have hi : List.finRange m = ordered Finset.univ := by
    rw [List.finRange]
    exact increasing (s:=⟨m,id⟩) ⟨fun {_ _} h => h, fun i => ⟨i,rfl⟩⟩
  rw [rules,hi,guard_eq,q.order,List.flatMap_map]
  exact congrArg₂ HAppend.hAppend
    (List.flatMap_congr fun i _ => first_eq _ v.seen i)
    (List.flatMap_congr fun i _ => at_eq _ v.sent i)

theorem weight_bound (q : Ledger a₀) :
    weight a₀.guards ≤ 330000*m := by
  have hs : weight (Circuit.collect a₀.step) ≤ 50000*m := by
    refine (collect_weight (c := fun _ => 50000) ?_).trans ?_
    · intro i
      unfold Archive.step
      split
      · simp
      · exact (Memo.guards_bound _ (fun _ => row_bound)).trans (by decide)
    · simp [Nat.mul_comm]
  have hr : weight ((serial a₀.itemKey).flatMap fun i => a₀.route i.1 i.2) ≤ 280000*m := by
    refine (weight_bind (n:=280000) ?_).trans ?_
    · intro i _
      exact (Memo.guards_bound _ (fun _ => detector_bound)).trans (by decide)
    · rw [serial_length]
      have := q.bound
      omega
  rw [guard_eq,weight_append]
  omega

def archivePrice (m : ℕ) := 128*(330000*m+16*m+1)

@[macro_inline] def saved (v : Annex a₀) (q : Ledger a₀) :
    Run (Travel.Rules m p) :=
  let x := rules v q
  .step x (128*(weight x+16*m+1))

theorem saved_ok (v : Annex a₀) (q : Ledger a₀) :
    Post (saved v q) (archivePrice m) 0 (fun r => r=a₀.guards) := by
  simp only [saved,rules_eq,Run.step]
  exact ⟨rfl,Nat.mul_le_mul_left _ (by have := weight_bound q;omega),le_rfl⟩
end Protect
end Rank2.UniformForest.Interior
