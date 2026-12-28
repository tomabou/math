import GMP.Panels.Registry

/-!
# The shared registry of the near tables

The listener is empty. The palette and all historical row lists belong
to this one registry and are charged once, independently of how often a
row occurs in the numerical tables. Only the lists of the smaller colors
are relabeled. The registry's inverse permutation restores the logical
color even after the two physical names are exchanged.
-/

namespace GMP.Hues

open GMP.Cost GMP.Panels GMP.Structures.Mutations

abbrev State := Registry.State Bool

def silent : Registry.Listener Bool := fun z => ret z.1

theorem silent_checked : Checked Bit silent := by certify_cost

def empty : Registry.Model Bool := fun _ _ k => k = 0

variable {N : ℕ}

theorem funded : Funded silent (Registry.Legal N) empty 0 := by
  constructor
  · intro x y le legal
    exact ⟨Multiset.nodup_of_le (Multiset.map_le_map le) legal.distinct,
      fun a ha => legal.good a (Multiset.mem_of_le le ha)⟩
  · intro s x y c k _ _ _ _
    exact ⟨0,rfl,Nat.zero_le _⟩

def Valid (u : Front (Fin N)) (z : State) : Prop :=
  ∃ φ, Registry.Registration empty u φ z 0

def bank (u : Front (Fin N)) (_ : State) := 40*u.relabel

theorem bank_le (u : Front (Fin N)) (z : State) :
    bank u z ≤ 40*(N*N.log2) := by
  have e := u.relabel_le
  rw [Fintype.card_fin] at e
  exact Nat.mul_le_mul_left 40 e

def erase := Registry.erase silent

def merge := Registry.merge silent

theorem erase_checked : Checked Bit erase := Registry.erase_checked _ silent_checked
theorem merge_checked : Checked Bit merge := Registry.merge_checked _ silent_checked

variable {u : Front (Fin N)} {z : State} {i j : Fin N}

theorem Valid.erase (ok : Valid u z) (live : u.keep i = true) (depth : ℕ) :
    let v := Hues.erase (z,depth,i.val)
    Valid (u.erase i) v.1 ∧ v.2 + bank (u.erase i) v.1 ≤ bank u z + 80 := by
  obtain ⟨φ,h⟩ := ok
  obtain ⟨k,next,bill⟩ := h.erase funded live depth
  have eq : k = 0 := next.active
  subst k
  exact ⟨⟨φ,next⟩,by simpa only [Registry.allowance,Nat.zero_add,Nat.mul_zero,Hues.erase,bank] using bill⟩

theorem Valid.merge (ok : Valid u z) (diff : u.tint i ≠ u.tint j) (depth : ℕ) :
    let v := Hues.merge (z,depth,(u.tint j).val,(u.tint i).val)
    Valid (u.join i j) v.1 ∧ v.2 + bank (u.join i j) v.1 ≤ bank u z + 80 := by
  obtain ⟨φ,h⟩ := ok
  obtain ⟨ψ,k,next,bill⟩ := h.merge funded diff depth
  have eq : k = 0 := next.active
  subst k
  exact ⟨⟨ψ,next⟩,by simpa only [Registry.allowance,Nat.zero_add,Nat.mul_zero,Hues.merge,bank] using bill⟩

/-- The probe returns the current logical name and a physical name.
Only the logical name is supplied to a near table. -/
theorem Valid.probe (ok : Valid u z) (i : Fin N) :
    let v := Registry.probe (z,i.val)
    v.1.1 = u.keep i ∧ v.1.2.1 = (u.tint i).val ∧ v.2 = 4 := by
  obtain ⟨_,h⟩ := ok
  rw [h.probe]
  exact ⟨rfl,rfl,rfl⟩

end GMP.Hues
