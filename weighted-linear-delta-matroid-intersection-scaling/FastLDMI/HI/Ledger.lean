import FastLDMI.HI.Store

/-!
# Charging block interiors without copying them each round

A block is logged once, at its creation. Its counter advances once at
the end of each round in which the block is still current. Contraction
closes the counters of the old blocks by testing their identifiers
against the new mask. The old masks are retained by reference.
-/
namespace FastLDMI.HI
open LDMI Finset

structure LogItem (U : Type) where
  name : U
  zone : Finset U
  live : Bool
  weight : ℕ

abbrev Ledger (U : Type) := List (LogItem U)

namespace Ledger
variable {U : Type} [DecidableEq U]

def cuts (L : Ledger U) : CutList U := L.map fun r => (r.zone,r.weight)
def pulse (L : Ledger U) : CutList U := L.map fun r => (r.zone,if r.live then 1 else 0)
def close (H : Finset U) (r : LogItem U) : LogItem U :=
  { r with live := if r.name ∈ H then false else r.live }
def add (L : Ledger U) (H : Finset U) (e : U) : Ledger U :=
  ⟨e,H.erase e,true,0⟩ :: L.map (close H)
def advance (r : LogItem U) : LogItem U :=
  { r with weight := r.weight + if r.live then 1 else 0 }
def tick (L : Ledger U) : Ledger U := L.map advance

variable (L : Ledger U) (H : Finset U) (e x y : U)

@[simp] theorem cuts_add : cuts (add L H e) = (H.erase e,0) :: cuts L := by
  simp [cuts,add,close,Function.comp_def]

@[simp] theorem charge_add : charge (cuts (add L H e)) x = charge (cuts L) x := by
  simp [charge]

@[simp] theorem dist_add : CutList.dist (cuts (add L H e)) x y = CutList.dist (cuts L) x y := by
  simp [CutList.dist]

omit [DecidableEq U] in
theorem membership {z : Finset U × ℕ} : z ∈ cuts L ↔ ∃ r ∈ L, (r.zone,r.weight) = z :=
  List.mem_map

theorem dist_tick : CutList.dist (cuts (tick L)) x y =
    CutList.dist (pulse L) x y + CutList.dist (cuts L) x y := by
  induction L with
  | nil => rfl
  | cons r l ih =>
    simp only [tick,advance,cuts,pulse,CutList.dist,List.map_cons,List.sum_cons] at *
    by_cases a : x ∈ r.zone ↔ y ∈ r.zone <;> by_cases k : r.live = true <;> simp only [a,k,if_false,if_true] <;> omega

theorem charge_tick : charge (cuts (tick L)) x = charge (cuts L) x + charge (pulse L) x := by
  induction L with
  | nil => rfl
  | cons r l ih =>
    simp only [tick,advance,cuts,pulse,charge,List.map_cons,List.sum_cons] at *
    by_cases a : x ∈ r.zone <;> by_cases k : r.live = true <;> simp only [a,k,if_false,if_true] <;> omega

/-- The charge of every cut that contains the whole given zone. -/
def cover (D : CutList U) (Z : Finset U) : ℤ :=
  (D.map fun s => if Z ⊆ s.1 then (s.2 : ℤ) else 0).sum

@[simp] theorem cover_add (Z : Finset U) : cover (cuts (add L H e)) Z = cover (cuts L) Z := by
  simp [cover]

theorem cover_tick (Z : Finset U) :
    cover (cuts (tick L)) Z = cover (cuts L) Z + cover (pulse L) Z := by
  induction L with
  | nil => rfl
  | cons r l ih =>
    simp only [tick,advance,cuts,pulse,cover,List.map_cons,List.sum_cons] at *
    by_cases a : Z ⊆ r.zone <;> by_cases k : r.live = true <;> simp only [a,k,if_false,if_true] <;> omega

theorem cover_le_charge {Z : Finset U} (hx : x ∈ Z) : cover (cuts L) Z ≤ charge (cuts L) x := by
  induction L with
  | nil => exact le_rfl
  | cons r l ih =>
    simp only [cuts,cover,charge,List.map_cons,List.sum_cons] at *
    by_cases a : Z ⊆ r.zone
    · rw [if_pos a,if_pos (a hx)]
      omega
    rw [if_neg a]
    split <;> omega

end Ledger
end FastLDMI.HI
