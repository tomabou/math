import GMP.Panels.Decoder.Tracing
import GMP.Panels.Decoder.Written

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}

open GMP.Cost GMP.Structures.Generation GMP.Reduction.ArrayCode

variable {E A : Type} {L M N : Registers} {I : Edges} {T : Graph (p+1) p}
  {P : Fragment p} {F : Forest P.D} {s : Store} {b₀ : Array Bool}


variable {S : Stroke p} {U : S.Timeline} {idx : Array ℕ}

theorem trace_spec (tree : Encodes b₀ S.tree) (ord : U.order idx) :
    let z := Decoder.trace (2*p,b₀,idx)
    z.1.1.1 = (2*p,b₀,idx) ∧ U.Owners (2*p) z.1.2 ∧ z.2 ≤ 3+40*p := by
  let I := fun i (s : WalkState) =>
    s.1.1 = (2*p,b₀,idx) ∧ U.Cursor i s.1.2 ∧ U.Owners i s.2
  have init : I 0 (((2*p,b₀,idx),0),Array.replicate (2*p) 0) := by
    exact ⟨rfl,U.root_cursor,by simp,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  have step (i) (h : i < 2*p) (s : WalkState) (old : I i s) :
      I (i+1) (walkAt i s).1 ∧ (walkAt i s).2 ≤ 15 := by
    rcases s with ⟨⟨head,v⟩,src⟩
    obtain ⟨rfl,cur,ok⟩ := old
    let j : Fin (2*p) := ⟨i,h⟩
    have read : idx[i]? = some (address (U.pos j)) := ord.2 j
    obtain ⟨next,tm⟩ := nextOwner_spec (i:=j) tree idx cur ok
    dsimp only at tm
    simp only [walkAt,Cost.bind,Cost.read,read,Option.getD_some,Cost.edit,Cost.write]
    exact ⟨⟨rfl,next,ok.edit (i:=j) cur⟩,by omega⟩
  obtain ⟨done,tm⟩ := loop_bound I init step
  simp only [Decoder.trace,Cost.bind,Cost.extend,Cost.alloc]
  exact ⟨done.1,done.2.2,by omega⟩

end GMP.Panels.Decoder
