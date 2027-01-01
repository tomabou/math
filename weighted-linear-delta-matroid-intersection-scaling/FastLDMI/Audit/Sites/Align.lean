import FastLDMI.Audit.Sites.Regroup
import FastLDMI.Execution.Header
import FastLDMI.Blocking.Pipe.Tier.Align

/-!
Replay on an installed header. `alignRows` reads the original descriptor
retained by `enter`. In particular `RegroupRows` is started directly on
the header's cached row list. Time includes the same calls to the table,
direction and update programs as `Work.align`.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}


open FastLDMI.Blocking FastLDMI.Blocking.Tree FastLDMI.Blocking.Tree.Front
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Numeric Numeric.Power
open Control
open MM.Schur (Sq)
noncomputable section

variable [DecidableEq K] {N b c t : ℕ} {axis : Axis (Fin N)} {g : Fin N → Fin N}
  {B : Sq K N} {S : Finset (Fin N)} {L : List (Label (Fin N) K)}
  {ll : List (Tree.Group N K)} {z z' : Physical N K} {xs : List (Header N K)}


open Tree.Tier

def alignRows (s : Latch (Fin N)) (g : Fin N → Fin N) (θ : MM.Kernels) (B : Sq K N)
    (x : Header N K) (U : Finset (Fin N)) (pkt : Physical.Packet K N)
    (R : List (Fin N)) (n : ℕ) :=
  let r := Archive.meet x.mask U
  let u := Stretch.bearing s θ B r.value x.data.site.normal
  let p := Patch.run θ B pkt x.mask
  ∃ j, RegroupRows g p.value U x.data.rows u.value R j ∧
    n = fields 2+fields 3+callWith 2+r.cost+callWith 5+u.cost+callWith 4+p.cost+
      callWith 6+j+produce 2

theorem align_iff {x : Header N K} {s : Latch (Fin N)} {θ : MM.Kernels}
    {U : Finset (Fin N)} {pkt : Physical.Packet K N} (v : x.Valid axis) :
    Work.align s axis g θ B x.view U pkt S m ↔
      ∃ R, alignRows s g θ B x U pkt R m ∧ R.toFinset = S ∧ Ready axis R := by
  constructor
  · rintro ⟨j,q,e⟩
    obtain ⟨R,w,rfl,t⟩ := (regroup_iff v).mp q
    exact ⟨_,⟨_,w,e⟩,rfl,t⟩
  rintro ⟨R,⟨j,q,e⟩,rfl,_⟩
  exact ⟨_,(regroup_drop v q).1,e⟩

end
end FastLDMI.Audit.Sites
