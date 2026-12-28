import GMP.Panels.VirtualCenter
import GMP.Panels.ResiduePivot

/-!
# Entry and exit contacts of the expanded root table

The optional empty position represents all the unused physical names.
The mask on levels makes the residual a complementary table on the
whole indexing type, including numbers outside the record interval.
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair
abbrev SignalSpace (n m : ℕ) := Node n m → Bit
abbrev Label := Face.Stair.Choice h.Group (SignalSpace n m)
abbrev Plug := UMP.Shell.Chain.V h.Label (Fin n)
abbrev Terminal := Option h.Plug

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}

def inlet (g : h.Group) (j : ℕ) : h.Terminal := some (.inl (g,j-1,0))

def outlet (g : h.Group) (j : ℕ) (C : SignalSpace n m) : h.Terminal :=
  some (.inr (.inl (g,j-1,C)))

def supply (z : Fin n) : h.Terminal :=
  some (.inr (.inr z))

def age : h.Terminal → ℕ
  | none => 0
  | some u => UMP.Shell.Chain.age Prod.fst (fun v => v.2.1)
      h.birth (fun _ => 0) (2*k+1) u

noncomputable def expand : h.Terminal → h.Terminal → Bit
  | some x, some y => full h.rootTable x y
  | _, _ => 0

noncomputable def plate : Matrix h.Terminal h.Terminal Bit :=
  .of fun x y => if h.age x + h.age y = 2*k+1 then h.expand x y else 0

theorem age_in (pos : 0 < j) : h.age (h.inlet g j) = h.inAltitude g j := by
  change 2*k+1-(h.birth g+(j-1)) = 2*k+2-(h.birth g+j)
  omega

theorem age_out (pos : 0 < j) (C : SignalSpace n m) :
    h.age (h.outlet g j C) = h.altitude g j := by
  change h.birth g+(j-1)+1 = h.birth g+j
  omega

theorem age_supply (z : Fin n) : h.age (h.supply z) = 0 := rfl

theorem expand_swap (x y : h.Terminal) : h.expand x y = h.expand y x := by
  rcases x with _|x <;> rcases y with _|y <;> try rfl
  exact (Layout.full_skew h.root_law.skew x y).trans
    ((show ∀ a : Bit, -a = a by decide) _)

theorem swap_contact (x y : h.Terminal) : h.plate x y = h.plate y x := by
  simp only [plate,Matrix.of_apply,h.expand_swap x y,Nat.add_comm (h.age x)]

theorem contact_grade (x y : h.Terminal) (hit : h.plate x y ≠ 0) :
    h.age x + h.age y = 2*k+1 := by
  simp only [plate,Matrix.of_apply] at hit
  exact of_not_not fun off => hit (ite_eq_right off)

theorem contact_zero (y : h.Terminal) : h.plate none y = 0 := by
  simp [plate,expand]

theorem clears (e : h.age c₁ + h.age c₂ = 2*k+1) : h.plate c₁ c₂ = h.expand c₁ c₂ :=
  ite_eq_left e

end GMP.Panels.FrozenChart
