import Rank2.Online.Address
import Rank2.Reduce.Clause
import Rank2.Internal.SeatTape

/-!
# Direct addresses of occupied slots

The slot itself carries the coordinate needed to read the local
weights. An occurrence in the ambient support is used only in the
specification, never for a search back to the local coordinate.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Layout.Seat
open Internal Large Large.Flow
variable {m q n k : ℕ} {K : Type} [Field K] [DecidableEq K]
  {s : Layout m q} {i : Fin m} {j : Fin q} {S : Area m} {g : Gauge K}
  {W : Wire} {x : W K}

abbrev Position (s : Layout m q) := {r : Line q // (s.slot r.1).isSome = true}

def source (s : Layout m q) (u : Position s) : Line m :=
  ((s.slot u.val.1).get u.property,u.val.2)

theorem source_slot (s : Layout m q) (u : Position s) :
    s.slot u.val.1 = some (source s u).1 := (Option.some_get _).symm

def pin (s : Layout m q) (u : Position s) : s.Pin :=
  ⟨source s u,mem.mpr ⟨_,source_slot _ _⟩⟩

theorem pin_index (s : Layout m q) (u : Position s) : s.index (pin s u) = u.val :=
  Prod.ext (s.unique (s.index_eq _) (source_slot _ u)) rfl

theorem onto (s : Layout m q) : Function.Surjective (pin s) := by
  intro a
  let u : Position s := ⟨s.index a,by rw [s.index_eq];rfl⟩
  exact ⟨u,s.injective (pin_index s u)⟩

def partner (s : Layout m q) (L : Route q) (u : Position s) : Line m :=
  let r := L.root u.val
  if u.val ∈ L.live then
    match s.slot r.1 with
    | some j => (j,r.2)
    | none => source s u
  else source s u

def edge (s : Layout m q) (L : Route q) (u : Position s) : Ends m :=
  ⟨source s u,partner s L u,decide (u.val ∈ L.live)⟩

theorem partner_eq (s : Layout m q) (L : Route q) (u : Position s) :
    partner s L u = s.peer L (pin s u) := by
  simp only [peer,partner,pin_index]
  rfl

theorem edge_eq (s : Layout m q) (L : Route q) (u : Position s) :
    edge s L u = s.link L (pin s u) := by
  simp only [edge,link,partner_eq,pin_index]
  rfl

def occupied (s : Layout m q) : List (Line q) → List (Position s)
  | [] => []
  | i::l =>
    if h : (s.slot i.1).isSome then ⟨i,h⟩ :: occupied s l else occupied s l

theorem mem_occupied (s : Layout m q) (l : List (Line q)) (u : Position s) :
    u ∈ occupied s l ↔ u.val ∈ l := by
  induction l with
  | nil => simp [occupied]
  | cons i l ih =>
    rw [occupied,List.mem_cons]
    split
    · rw [List.mem_cons,ih,Subtype.ext_iff]
    · next hn =>
      have he : u.val ≠ i := by rintro rfl;exact hn u.property
      simp [he,ih]

theorem occupied_length (s : Layout m q) (l : List (Line q)) :
    (occupied s l).length ≤ l.length := by
  induction l with
  | nil => simp [occupied]
  | cons i l ih => rw [occupied];split <;> simp <;> omega

def positions (s : Layout m q) := occupied s (Online.ordered Finset.univ)

@[simp] theorem mem_positions (s : Layout m q) (u : Position s) : u ∈ positions s := by
  simp [positions,mem_occupied]

theorem length_le (s : Layout m q) : (positions s).length ≤ 2*q := by
  simpa [Line,mul_comm,positions] using occupied_length s (Online.ordered Finset.univ)

end Rank2.Local.Layout.Seat
