import GMP.Panels.BagLicence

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

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}

namespace Bag

variable {h} (B : h.Bag)

/-- Rule S is encoded by false, rule T by true. -/
def Closed (ε : Bool) (J : h.Peak) :=
  0 < B.count (.inl J) ∧ (ε = false ∨ k+1 ≤ B.height J)

def live (ε : Bool) (g : h.Group) (j : ℕ) (q : Option (Node n m)) :=
  B.count g < j ∧
  ∀ J : h.Peak, g = .inl J → ¬ B.Closed ε J ∧ ∀ x, q = some x → B.permits J x

def usable (ε : Bool) (d : h.Draft) := B.live ε d.group d.step d.key

def sense (ε : Bool) (r : Row n m) :=
  match h.unpack r with
  | none => False
  | some (.inl z) => z.val ∈ B.free
  | some (.inr d) => B.usable ε d

variable {ε : Bool}

theorem known (on : B.sense ε r) : h.allocatedRow r := by
  unfold allocatedRow
  intro e
  rw [sense,(h.area_zero r).mp e] at on
  exact on

theorem at_root {z : ↥h.roots} (read : h.unpack r = some (.inl z)) :
    B.sense ε r ↔ z.val ∈ B.free := by
  rw [sense,read]

theorem at_draft (read : h.unpack r = some (.inr d)) :
    B.sense ε r ↔ B.usable ε d := by
  rw [sense,read]

theorem at_slot (ok : h.readyAt g j b) (valid : h.copy g j q) :
    B.sense ε (h.loc g j b q) ↔ B.live ε g j q :=
  B.at_draft (h.loc_read ok valid)

theorem at_shell :
    B.live ε (.inl J) j q ↔
      B.count (.inl J) < j ∧ ¬B.Closed ε J ∧ ∀ x, q = some x → B.permits J x := by
  rw [live]
  simp

theorem at_direct :
    B.live ε (.inr p) j q ↔ B.count (.inr p) < j := by simp [live]

theorem at_zero :
    B.live ε (.inl J) j none ↔ B.count (.inl J) < j ∧ ¬B.Closed ε J := by
  simp [B.at_shell]

theorem at_exit :
    B.live ε (.inl J) j (some x) ↔
      B.count (.inl J) < j ∧ ¬B.Closed ε J ∧ B.permits J x := by
  simp [B.at_shell]

theorem aligned (top : h.central r w) : B.sense ε r ↔ B.sense ε w := by
  obtain ⟨_,_,_,_,d,l,u⟩ := h.central_left top
  rw [B.at_draft l,B.at_draft u]

end Bag
end GMP.Panels.FrozenChart

