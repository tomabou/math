import FastLDMI.Blocking.Pipe.Tier.ChordUnion

/-! # Fold every emitted equality into the directory -/

open Finset LDMI
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Chord
open Micro Arms.Dag Spool Control
open MM (Result)
noncomputable section

set_option synthInstance.maxSize 2000
variable {I K D : Type} [LinearOrder I] [Field K] [DecidableEq K]
    {T S U V L H : Finset I} {A : I → I → K}
    {i j k : I} {x : I → K} {χ φ ψ : I → I}
    {o : Arms.Dag.Order I} {r : Room o}
    {g : Circuit I} {e : Gate I} {a b n m : ℕ} {l : List ℕ}

variable {t : ℕ → Option I} {p : ℕ → Bool} {u v : Option I} {c : List (I × I)}

open Directory
variable [Fintype I] {z : Directory I}


def weave (r : Room o) : Directory I → List (I × I) → Result (Directory I)
  | z,[] => ⟨z,readNode 0 + produce 1⟩
  | z,(i,j)::c =>
    let v := link r z i j
    let w := weave r v.value c
    ⟨w.value,readNode 2 + fields 2 + callWith 4 + v.cost + callWith 3 + w.cost + produce 1⟩

theorem weave_ok (f : z.Funded r) (h : Canonical T z.key) (s : Inside T c) :
    Canonical T (weave r z c).value.key ∧
    ∀ χ, Coarse T (weave r z c).value.key χ ↔ Coarse T z.key χ ∧ Joined χ c := by
  induction c generalizing z with
  | nil => simpa [weave,Joined] using h
  | cons e c ih =>
    obtain ⟨i,j⟩ := e
    obtain ⟨x,y⟩ := s (i,j) (.head _)
    obtain ⟨u,v,t⟩ := link_ok x y f h
    obtain ⟨w,p⟩ := ih u v (fun _ a => s _ (.tail _ a))
    refine ⟨w,fun χ => ?_⟩
    simp only [weave,p,t,Joined,List.forall_mem_cons,and_assoc]

theorem weave_cost (f : z.Funded r) (c : List (I × I)) :
    (weave r z c).cost + reserve r (weave r z c).value ≤
      720*r.term*c.length + reserve r z + 5 := by
  induction c generalizing z with
  | nil => simp only [weave,List.length_nil,mul_zero];scalar_charges
  | cons e c ih =>
    obtain ⟨i,j⟩ := e
    have a := link_cost f i j
    have b : (link r z i j).value.Funded r := by
      unfold link
      split
      · exact (f.combine i j).funded
      exact (f.combine j i).funded
    have x := ih b
    have y := f.cap.2.2
    simp only [weave,List.length_cons,mul_add,mul_one]
    scalar_charges

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Chord
