import FastLDMI.Global.Finder.Response

/-! # Placement of real and virtual columns at the root -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

variable {T I G V K : Type} [Fintype T] [Fintype I] [Fintype G] [Fintype V]
    [DecidableEq T] [DecidableEq I] [DecidableEq G] [DecidableEq V] [Field K]
    {F : Chart T I K} {x : Bed (Axes T I) K} {L : Matrix (Axes T I) (Axes T I) K}
    {a : Surface (plant F) All x L} {s : Shelf a.ports K}
    {D d : Finset (Axes T I)} {w : Finset I} {t : Finset T} {goal b n : ℕ}

namespace Slots
variable (u : Slots V)

def track : Track V V :=
  ⟨u.hub,fun x => if x ∈ u.usable then u.height x - 1 else 0⟩

def address (u : Slots (Axes T I)) : Axes T (Axes T I) → Axes T I
  | inl i => u.hub (inl i)
  | inr (inl z) => u.hub z
  | inr (inr z) => z

def awake (u : Slots V) : Axes T V → Prop
  | inr (inr z) => Shelf.openAxis u z
  | _ => True

instance (u : Slots V) (j : Axes T V) : Decidable (u.awake j) := by
  rcases j with _ | (_|_)
  · exact isTrue trivial
  · exact isTrue trivial
  exact inferInstanceAs (Decidable (Shelf.openAxis _ _))

def expose (u : Slots (Axes T I)) (B : Matrix (Axes T I) (Axes T I) K)
    (i j : Axes T (Axes T I)) : K :=
  if u.awake i then if u.awake j then B (u.address i) (u.address j) else 0 else 0

end Slots

theorem hub_row (z : Axes T I) :
    s.rows (s.slots.hub z) = Star.unitVec K (x.m z) := by
  change s.rows (a.ports (name x.m z)).val = _
  rw [s.row,(s.valid _).unit,Emit.head_blank]
  rfl

theorem columns (z : Axes T (Axes T I)) :
    a.layout.columns s.panel z = if s.slots.awake z then s.rows (s.slots.address z) else 0 := by
  rcases z with i | (u|u)
  · rw [if_pos (show s.slots.awake (inl i : Axes T (Axes T I)) from trivial),Slots.address,hub_row, a.single trivial (show (plant F).mate (inl i) = inl i from rfl)]
    rfl
  · rw [if_pos (show s.slots.awake (inr (inl u) : Axes T (Axes T I)) from trivial),Slots.address,hub_row]
    change loneV _ _ (Star.unitVec K _) = _
    rw [Emit.head_blank]
    rfl
  change loneV _ _ (if Shelf.openAxis s.slots u then s.raw.column u else 0) = _
  by_cases p : s.slots.awake (inr (inr u) : Axes T (Axes T I))
  · rw [if_pos p,if_pos (show Shelf.openAxis s.slots u from p)]
    rfl
  rw [if_neg p,if_neg (show ¬Shelf.openAxis s.slots u from p)]
  ext
  simp [loneV]

def dense (s : Shelf a.ports K) := gram s.rows (tight x.q x.B)

theorem expose : a.layout.base s.panel = s.slots.expose (dense s) := by
  ext i j
  change a.layout.columns s.panel i ⬝ᵥ tight x.q x.B *ᵥ a.layout.columns s.panel j = _
  rw [columns,columns,Slots.expose]
  by_cases p : s.slots.awake i
  · rw [if_pos p,if_pos p]
    by_cases q : s.slots.awake j
    · rw [if_pos q,if_pos q]; rfl
    rw [if_neg q,if_neg q,mulVec_zero,dotProduct_zero]
  rw [if_neg p,if_neg p,zero_dotProduct]

end
end FastLDMI.Global.Finder
