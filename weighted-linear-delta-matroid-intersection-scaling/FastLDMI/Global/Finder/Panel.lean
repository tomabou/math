import FastLDMI.Global.Finder.Surface

/-! # Visibility of columns in a public panel -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

variable {V U G T I K J : Type} [Fintype V] [Fintype U] [Fintype G] [DecidableEq V]
    [DecidableEq U] [DecidableEq G] [Field K]
    {k : V} {g : V → G} {h : Heads g} {C : Change V K}
    {S : Table V K} {W : Finset V → Prop} {D : Finset V}
    {r f : V → K} {l : ℤ} {B : Matrix V V K}
    {a : Arms.Allowed g} {R : Table.Tables g K}
    {L : G → Type} {P : Rep V K}

namespace Shelf
variable {s : Shelf h K} {i : G} {x y : V} {d e : Finset V}
    {p q : ∀ i, s.Label i}


def openAxis (s : Slots V) (x : V) : Prop := x ∈ s.usable ∧ x ≠ s.hub x
instance (s : Slots V) (x : V) : Decidable (openAxis s x) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem visible : s.ranking.live x ↔ openAxis s.slots x := by
  constructor
  · rintro ⟨u,z⟩
    obtain ⟨b,n⟩ := key_some (s := s) z
    refine ⟨b ▸ (s.usable u.val).mpr u.property,fun t => n (Subtype.ext ?_)⟩
    exact b.trans t
  rintro ⟨m,n⟩
  let i : Part g (g x) := ⟨x,rfl⟩
  refine ⟨⟨i,(s.usable i).mp m⟩,?_⟩
  exact if_neg (fun b => n (congrArg Subtype.val b))

def panel (s : Shelf h K) : Arms.Panel h g K :=
  ⟨fun x => if openAxis s.slots x then s.raw.column x else 0⟩

theorem active (v : s.Label (g x)) (n : s.key (g x) v = some x) :
    ((s.flags (g x)).arm v).vec (h (g x)) = 0 ∧
      s.panel.column x = ((s.flags (g x)).arm v).vec := by
  obtain ⟨b,z⟩ := key_some n
  refine ⟨(s.valid (g x)).hub _ v.property z,?_⟩
  have t : (⟨x,rfl⟩ : Part g (g x)) = v.val := Subtype.ext b.symm
  rw [show s.panel.column x = s.raw.column x from if_pos (visible.mp ⟨v,n⟩)]
  exact congrArg ((s.item (g x)).vector) t

theorem unused (m : ¬ s.ranking.live x) :
    s.panel.column x = 0 := if_neg (mt visible.mpr m)

theorem decode (z : s.ranking.Encoded d p) :
    s.read (s.ranking.toTrack.top d) = p := by
  have a : s.ranking.toTrack.top d = s.selected p := by
    ext j; exact (z j).trans ends
  rw [a]
  exact s.selected_inj (read_ok (allowed p))

end Shelf

end
end FastLDMI.Global.Finder
