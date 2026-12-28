import GMP.Hues.Book

namespace GMP.Hues

open GMP.Cost GMP.Panels

/-- This directory is used only for the two edits in a catalog.
The queries of the numerical tables use the separate scalar accessors. -/
def directory : Dispatch.Directory State where
  seek := ⟨fun z => ret (z.1,false,0,0,0,0),by certify_cost⟩
  erase := ⟨erase,erase_checked⟩
  merge := ⟨merge,merge_checked⟩
  insert := ⟨fun z => ret z.1,by certify_cost⟩
  advance := ⟨fun z => ret z.1,by certify_cost⟩
  dispose := ⟨fun z => ret z.1,by certify_cost⟩

variable {N : ℕ}

def catalog (level : Fin N → ℕ) : Colors.Catalog directory N where
  level := level
  valid := Valid
  credit := bank
  price := 80
  remove := fun _ _ ok i live => ok.erase live (level i)
  combine := fun _ _ ok i _ req _ => ok.merge req.2.2 (level i)

def start (a : Array Shell.Meta) : Run (Array Shell.Meta × State) :=
  Registry.setup silent (a,false)

theorem start_checked : Checked Bit start := by
  certify_cost [Registry.setup_checked silent silent_checked]

theorem seeded {a : Array Shell.Meta} {u : Front (Fin N)} (fit : Seed.Fits a u) :
    let v := start a
    v.1.1 = a ∧ Valid u v.1.2 ∧ v.2 + bank u v.1.2 ≤ 52*N+19+40*(N*N.log2) := by
  obtain ⟨eq,k,next,bill⟩ :=
    Registry.Registration.setup funded fit (show empty false 0 0 from rfl)
  have zero : k = 0 := next.active
  subst k
  exact ⟨eq,⟨_,next⟩,Nat.add_le_add (by simpa only [start,Nat.zero_add,Nat.add_zero] using bill)
    (bank_le _ _)⟩

end GMP.Hues
