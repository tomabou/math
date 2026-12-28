import GMP.Panels.Schedule.Withdrawn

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

attribute [local irreducible] charts pack

open Commit


open GMP.Shell.Closures

def ownerName (n m x : ℕ) : Row n m :=
  ⟨x % numRows n m,Nat.mod_lt _ (by unfold numRows numRecords GMP.Tree.capacity; omega)⟩

def owned (i : ℕ) (b : Bool) :=
  (GMP.Shell.Closures.members h.pack.1.1 i).map fun x => ownerName n m (x+b.toNat)

def lists : Owners (numRows n m) := fun i => (h.owned i false,h.owned i true)

theorem owned_fits (mem : j ∈ GMP.Shell.Closures.members h.pack.1.1 i) (b : Bool) :
    (ownerName n m (j+b.toNat)).val = j+b.toNat := by
  obtain ⟨short,ok⟩ := List.mem_filter.mp mem
  have lt := List.mem_range.mp short
  rw [h.row_count] at lt
  have even := (of_decide_eq_true ok).1
  apply Nat.mod_eq_of_lt
  unfold numRows at *
  cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

theorem owned_values (i : ℕ) (b : Bool) :
    (h.owned i b).map Fin.val =
      (GMP.Shell.Closures.members h.pack.1.1 i).map (· + b.toNat) := by
  rw [owned,List.map_map]
  exact List.map_congr_left (fun _ m => h.owned_fits m b)

theorem top_inside (J : h.Peak) : h.topID J < GMP.Tree.capacity n m :=
  GMP.Search.Names.bound _

theorem top_record (J : h.Peak) : h.topID J+1 < h.pack.1.1.size := by
  rw [h.row_count]
  have := h.top_inside J
  unfold numRows numRecords
  omega

theorem listed (J : h.Peak) :
    ListedOwner h.pack.2.2 h.lists (h.topID J) := by
  exact ⟨interval_of_closures h.prepared.closures (h.id_pos J) (h.top_record J)
    (h.owned_values _ false),interval_of_closures h.prepared.closures (h.id_pos J)
      (h.top_record J) (h.owned_values _ true)⟩

end GMP.Panels.FrozenChart

