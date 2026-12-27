import BDSearch
import ModelIndex
import SCHeight

/-!
# A nested loop over sparse trials

Every loop level skips or writes one coordinate. Repeated writes are allowed.
This handles empty index types and does not require zero to belong to the grid.
No support comparison or deduplication occurs in the algorithm.
-/

set_option autoImplicit false
noncomputable section

namespace BoundedRank.WS
variable {F : Type} {n g L : ℕ} {α : Type}

def grid (x : Fin g → F) : Finset F := by
  classical
  exact Finset.univ.image x

@[simp] lemma mem_grid {x : Fin g → F} {y : F} :
    y ∈ grid x ↔ ∃ j, x j = y := by
  classical
  simp [grid]

lemma grid_card {x : Fin g → F} (inj : Function.Injective x) : (grid x).card = g := by
  classical
  rw [grid, Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]

variable [Field F]

abbrev Cmd (n g : ℕ) := Option (Fin n × Fin g)

def overwrite (x : Fin g → F) (c : Cmd n g) (y : Point n F) : Point n F :=
  match c with
  | none => y
  | some (i,j) => Function.update y i (x j)

@[simp] lemma small_one_iff {x : Fin g → F} {y : Point n F} :
    Small 1 (grid x) y ↔ y = 0 := by
  constructor
  · rintro ⟨T,h,on,_⟩
    have : T = ∅ := Finset.card_eq_zero.mp (by omega)
    subst T
    exact funext fun i => on i (by simp)
  · rintro rfl
    exact ⟨∅,by simp,by simp [Grid,On]⟩

lemma small_succ {x : Fin g → F} {z : Point n F} :
    Small (L+2) (grid x) z ↔
      ∃ c : Cmd n g, ∃ y, Small (L+1) (grid x) y ∧ overwrite x c y = z := by
  constructor
  · rintro ⟨T,lt,h⟩
    rcases T.eq_empty_or_nonempty with e|⟨i,hi⟩
    · subst T
      exact ⟨none,z,⟨∅,by simp,h⟩,rfl⟩
    obtain ⟨j,hj⟩ := mem_grid.mp (h.2 i hi)
    refine ⟨some (i,j), Function.update z i 0, ⟨T.erase i, ?_, ?_, ?_⟩, ?_⟩
    · have hlt := Finset.card_lt_card (Finset.erase_ssubset hi)
      omega
    · intro k hk
      by_cases e : k = i
      · subst k; rw [Function.update_self]
      · rw [Function.update_of_ne e]
        exact h.1 k (fun hk' => hk (Finset.mem_erase.mpr ⟨e,hk'⟩))
    · intro k hk
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hk
      rw [Function.update_of_ne ne]
      exact h.2 _ mem
    · simp [overwrite,hj]
  · rintro ⟨(_ | ⟨i,j⟩),y,⟨T,lt,on,inside⟩,rfl⟩
    · exact ⟨T,by omega,on,inside⟩
    refine ⟨insert i T,(Finset.card_insert_le _ _).trans_lt (Nat.succ_lt_succ lt),?_,?_⟩
    · intro k hk
      simp only [Finset.mem_insert, not_or] at hk
      rw [overwrite, Function.update_of_ne hk.1, on k hk.2]
    · intro k hk
      by_cases e : k = i
      · subst k
        rw [overwrite, Function.update_self]
        exact mem_grid.mpr ⟨j,rfl⟩
      · rw [overwrite, Function.update_of_ne e]
        exact inside k ((Finset.mem_insert.mp hk).resolve_left e)

/-- A depth L loop uses at most (1+n*g)^L leaf tests. -/
def walk (x : Fin g → F) : ℕ → (Point n F → Option α) → Option α
  | 0, P => P 0
  | L+1, P => Index.scan fun c : Cmd n g => walk x L (fun y => P (overwrite x c y))

theorem walk_some {x : Fin g → F} {P : Point n F → Option α} {a : α}
    (h : walk x L P = some a) : ∃ y, Small (L+1) (grid x) y ∧ P y = some a := by
  induction L generalizing P with
  | zero => exact ⟨0,small_one_iff.mpr rfl,h⟩
  | succ L ih =>
    rw [walk, Index.scan] at h
    obtain ⟨c,_,e⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨y,hy,ey⟩ := ih e
    exact ⟨_,small_succ.mpr ⟨c,y,hy,rfl⟩,ey⟩

theorem walk_none {x : Fin g → F} {P : Point n F → Option α} :
    walk x L P = none ↔ ∀ y, Small (L+1) (grid x) y → P y = none := by
  induction L generalizing P with
  | zero => simp [walk]
  | succ L ih =>
    rw [walk, Index.scan, List.findSome?_eq_none_iff]
    constructor
    · intro h z hz
      obtain ⟨c,y,hy,rfl⟩ := small_succ.mp hz
      exact (ih.mp (h c (Index.mem_enum c))) y hy
    · intro h c _
      exact ih.mpr (fun y hy => h _ (small_succ.mpr ⟨c,y,hy,rfl⟩))

/-- Return the first point passing the test, or report exhaustion. -/
def findSmall (L : ℕ) (x : Fin g → F) (P : Point n F → Bool) : Option (Point n F) :=
  match L with
  | 0 => none
  | k+1 => walk x k (fun y => if P y then some y else none)

lemma findSmall_some {x : Fin g → F} {P : Point n F → Bool} {y : Point n F}
    (h : findSmall L x P = some y) : Small L (grid x) y ∧ P y = true := by
  cases L with
  | zero => contradiction
  | succ k =>
    obtain ⟨z,hz,e⟩ := walk_some (x := x) (L := k)
      (P := fun z => if P z then some z else none) h
    split at e
    · have eq := Option.some.inj e
      subst y
      exact ⟨hz,by assumption⟩
    · contradiction

lemma findSmall_none {x : Fin g → F} {P : Point n F → Bool} :
    findSmall L x P = none ↔ ¬∃ y, Small L (grid x) y ∧ P y = true := by
  cases L with
  | zero => simp [findSmall,Small]
  | succ k =>
    rw [findSmall, walk_none]
    simp

lemma small_height [Height F] {H : ℕ} {x : Fin g → F} {y : Point n F}
    (hx : ∀ j, ht (x j) ≤ H) (hy : Small L (grid x) y) (i : Fin n) : ht (y i) ≤ H := by
  obtain ⟨T,_,on,inside⟩ := hy
  by_cases hi : i ∈ T
  · obtain ⟨j,hj⟩ := mem_grid.mp (inside i hi)
    rw [← hj]
    exact hx j
  · simp [on i hi]

end BoundedRank.WS
