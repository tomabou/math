import GMP.Correction.Opens

/-! # A combination of two columns on the same active rectangle -/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix

variable {J K : h.Peak}

open GMP.Trail GMP.Search.Names
variable {L : Library} {a₁ b₁ : Node n m} {r w : Row n m} {d : ℕ}

open Commit

open GMP.Plugs
variable {c₁ c₂ : h.Terminal} {v : h.Tile} {v₀ : h.Draft}
  {b : Bool} {z₀ : Fin n} {p₁ p₂ : Units} {S : Plugs.Store}

open GMP.Shell.Meta GMP.Cost Plugs

variable {W : Type} {get : Plugs.Get W} {w₀ : W}
  {R : Array Tree.Row} {P : Tour.Points} {rot : ℕ → ℕ} {X : Array ℕ} {c c₁' c₂' : ℕ}
  {o : Flag n m}

open GMP.Contact
variable {v₁ v₂ : Mark} {B : h.Bag} {g' : h.Group}

variable {r₁ r₂ r₃ : Row n m} {ε : Bool} {D₁ : Front (Row n m)}
attribute [local irreducible] pack

open Face.Stair GMP.Refresh GMP.Rays
variable {g : h.Group} {C E : SignalSpace n m} {rank : ℕ → ℕ}

open GMP.Cords GMP.Queries
open GMP.Queries.Tracks (Pairs)
variable {α β : Ticket} {u₁ u₂ : Couple}


open GMP.Queries.Channels
open GMP.Queries.Anchor (Cuts)
variable {Z : Commit.Positions (Row n m)} {B' : h.Bag} {ℓ ℓ' : Tracks.Ledger G}

open GMP.Queries.Anchor (tokens Within)
open GMP.Queries.Thresholds (Journal)
variable {T T' : h.Itinerary} {lane limit : ℕ} {N : ℕ} {d₀ : Fin (k+1)}
  {j₀ : Fin 2}

variable {sel : ℕ} {ban : Classes.Ban} {A : h.Bag} {cut : Anchor.Cuts}
  {axes : Row n m → List ℕ} {tab : Classes.Table Tracks.Badge}
namespace Bag
variable {h}

noncomputable def pastValue (A : h.Bag) (ε : Bool) (D₁ : Front (Row n m))
    (r w : Row n m) (j : ℕ) :=
  (Dispatch.lookup (A.view ε).virtual D₁ r w).column j

theorem Drift.mixed (prior : A.Drift B ε d cut lane limit axes)
    (l : B.sense ε r) (s : B.sense ε w) (grade : h.rank r = d+1)
    (same : h.rank r = h.rank w) (D₁ : Front (Row n m)) (j : ℕ) :
    Expansion cut lane limit (B.ordinary ε d) axes
      (A.pastValue ε D₁ r w j) (B.pastValue ε D₁ r w j) := by
  have left := prior (h.token r) l grade
  have right := prior (h.token w) s (same.symm.trans grade)
  rw [pastValue,pastValue,Dispatch.Lookup.column,Dispatch.Lookup.column]
  split_ifs
  · exact left
  · exact right
  exact left.add right

theorem first_value (simple : A.SimpleAt ε)
    (lib : Valid h L) (stored : Materialized (k,L,h.pack.1.1) S)
    (showing : Tour.Realizes G A.activeAt rot rank)
    (l : A.sense ε r) (grade : h.rank r = d+1)
    (low : A.ordinary ε d w) (far : h.Apart r w) :
    Cords.touch rank (body h S true w) (body h S false r) =
      (A.view ε).virtual.A r w := by
  have pos : 0 < h.rank r := by omega
  have take := h.virtual_access lib stored (A.known l) false (fun _ => pos)
  have eq := A.physical_contact simple lib stored showing (e₀ := h.token r)
    l grade take low far
  rw [← grade] at eq
  exact eq.symm

namespace Inquiry
variable (msg : B.Inquiry ε D₁ r w sel ban)

include msg in
theorem orig (simple : A.SimpleAt ε)
    (lib : Valid h L) (stored : Materialized (k,L,h.pack.1.1) S)
    (showing : Tour.Realizes G A.activeAt rot rank)
    (old : ∀ v, B.sense ε v → A.sense ε v)
    (valid : Posts.Permitted D₁ ban r₃)
    (level : h.rank r = h.rank r₃+1) (side : h.suspended r₃ = b)
    (real : (B.filterAt r w sel b).1 = false) :
    Cords.both rank (body h S true r₃) (B.raysAt S r w sel) =
      A.pastValue ε D₁ r w (B.purpose r w sel) r₃ := by
  obtain ⟨plain,left,right⟩ := msg.passage valid level side real
  have low : A.ordinary ε (h.rank r₃) r₃ := ⟨old _ (B.kept_at msg.refines valid.1),rfl,plain⟩
  have l (on : B.purpose r w sel ≠ 1) :=
    first_value simple lib stored showing (old _ msg.first) level low (left on).2
  have z (on : B.purpose r w sel ≠ 0) :=
    first_value simple lib stored showing (old _ msg.second) (msg.same.symm.trans level)
      low (right on).2
  rw [raysAt,bundle_touch l z,pastValue,Dispatch.Lookup.column]
  split_ifs <;> rfl

end Inquiry
end Bag
end GMP.Panels.FrozenChart
