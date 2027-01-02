import NR15.Root.HighBids

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Glide
open NR15.Flag NR53.Forest NR53.Phys NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F]

variable {t : Stage F} {x : Digit.Frame F} {G : Parts t x} {f : Fin (width t x) → ℕ}
    {s : Search.Labels} {K : Grid F} {p : Mouth.Scale}
local notation "S" => Snapshot.live (t.read x)
local notation "D" => Snapshot.dual (t.read x)
local notation "B" => Snapshot.chosen (t.read x)
local notation "W" => markedCost t.charge (Snapshot.marks (t.read x))
local notation "A" => t.array.matrix

def allocation (t : Stage F) (x : Digit.Frame F) (s : Search.Labels) (p : Mouth.Scale) :=
  Glow.filter (offer t x) (granted t x s p)

def mass (t : Stage F) (x : Digit.Frame F) (s : Search.Labels) (p : Mouth.Scale) :=
  Glow.volumes p s (label t x s)

theorem issue_eq (k : Fin (width t x)) :
    choose t x s p k.val = allocation t x s p k := by
  rw [choose,tab_in _ _ k.isLt,allocation,Glow.filter]
  by_cases e : accept t x s p k.val = true <;> simp [granted,offer,e]

theorem admitted (k : Fin (width t x)) :
    granted t x s p k ↔ quick t x = true ∨ mass t x s p k ≤ p.2.2 := by
  simp [granted,accept,masses,mass]

theorem all (h : quick t x = true) :
    allocation t x s p = offer t x := funext fun k => ite_eq_left (admitted k |>.mpr (.inl h))

variable (a : Consent.Sites t x G f)
include a

theorem reduced (h : quick t x ≠ true) :
    allocation t x s p = G.width S (Sparse.taper f (mass t x s p) p.2.2) := by
  rw [allocation,(special a h).1]
  funext k
  simp only [Glow.filter,admitted,h,Locations.width,Sparse.taper]
  split_ifs <;> grind

theorem feasible :
    Feasible A W (G.move D (allocation t x s p)) B S := by
  by_cases z : quick t x = true
  · rw [all z,ordinary a z]
    exact (Root.Sites.safe a.forest.fits a.working.ready.valid (fun i _ =>
      Locations.first_room a.forest.fits a.working.ready.coherent
        a.working.ready.valid a.working.ready.exhausted i)).2
  rw [reduced a z]
  exact (a.choices.apply a.forest.fits a.working.ready.valid (fun _ _ => Sparse.down ..)).2

theorem choice :
    (t.read (result t x s p)).dual = G.move D (allocation t x s p) := by
  have y : (t.read (result t x s p)).dual =
      Phase.readTree t.rows (Forest.shift t.rows (Consent.tree t x) (atlas t x) (choose t x s p)) := rfl
  rw [y,atlas,Rule.shift_eq a.forest]
  exact congrArg (G.move D) (funext fun k => issue_eq k)

theorem payment (i : Fin t.rows) :
    allocation t x s p (G.site i) + change t x s p i.val = duration t x := by
  have m := (before a).2 (G.site i)
  rw [change,tab_in _ _ i.isLt,show names t x i.val = (G.site i).val from (a.forest.seat i).symm,
    issue_eq]
  unfold allocation Glow.filter
  split <;> omega

theorem fits : Motion.Fits A t.charge t.a.2.2.2.1 (task t x s p) := by
  refine ⟨rfl,a.working.stored,?_,?_⟩
  · intro i _
    change (D).price i - (change t x s p i.val : ℤ) =
      (t.read (result t x s p)).dual.price i - duration t x
    rw [choice a]
    simp only [Locations.move]
    have := payment (s:=s) (p:=p) a i
    omega
  change Feasible A W (t.read (result t x s p)).dual B S
  rw [choice a];exact feasible a

theorem prepared : Snapshot.Prepared A t.charge (t.read (result t x s p)) := by
  have l := Glow.partial_legal (before a).1 (granted t x s p)
  refine ⟨(fits (s:=s) (p:=p) a).valid,?_,?_,(Consent.vertices ..).ge⟩
  · rw [choice a];exact Locations.preserve a.forest.paths a.working.ready.coherent l
  rw [choice a];exact a.working.ready.nested.moved _ _

end Glide
end NR15.Root.High
