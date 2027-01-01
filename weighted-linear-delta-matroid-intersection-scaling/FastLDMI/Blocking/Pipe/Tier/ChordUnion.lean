import FastLDMI.Blocking.Pipe.Tier.ChordFuse

/-! # One equality edge, with the smaller index retained -/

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


def link (r : Room o) (z : Directory I) (i j : I) : Result (Directory I) :=
  let u := if z.key i ≤ z.key j then combine r z i j else combine r z j i
  let lookup := callWith 2 + 3*fetch1 + test1 + produce 1
  ⟨u.value, fields 8 + 2*lookup + test1 + callWith 4 + u.cost + produce 1⟩

theorem link_ok (a : i ∈ T) (b : j ∈ T) (f : z.Funded r) (h : Canonical T z.key) :
    (link r z i j).value.Funded r ∧ Canonical T (link r z i j).value.key ∧
    ∀ χ, Coarse T (link r z i j).value.key χ ↔ Coarse T z.key χ ∧ χ i = χ j := by
  by_cases e : z.key i ≤ z.key j
  · simp only [link,if_pos e,(f.combine i j).value]
    exact ⟨(f.combine i j).funded,h.fused a e,fun _ => fuse_iff a b⟩
  simp only [link,if_neg e,(f.combine j i).value]
  refine ⟨(f.combine j i).funded,h.fused b (le_of_not_ge e),fun χ => ?_⟩
  exact (fuse_iff b a).trans (and_congr_right fun _ => eq_comm)

theorem link_cost (f : z.Funded r) (i j : I) :
    (link r z i j).cost + reserve r (link r z i j).value ≤
      640*r.term + reserve r z := by
  have k := f.cap.2.2
  by_cases e : z.key i ≤ z.key j
  · have := (f.combine i j).cost
    simp only [link,if_pos e]
    scalar_charges
  have := (f.combine j i).cost
  simp only [link,if_neg e]
  scalar_charges

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Chord
