import NR53.Digits

/-! Merging two classes under the first of their two names. No
assumption is made about rank, the layout of classes, or their names. -/
set_option autoImplicit false
namespace NR53.Union
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {e : V → ℕ} {b : V → V}
  {x y v : V}

def group (b : V → V) (x : V) := univ.filter (fun v => b v = b x)
def size (b : V → V) (x : V) := (group b x).card

def join (b : V → V) (x y v : V) := if b v = b y then b x else b v

@[simp] theorem member : v ∈ group b x ↔ b v = b x := by simp [group]

theorem size_bound (b : V → V) (x : V) : size b x ≤ Fintype.card V :=
  card_le_univ _

theorem size_same (h : b x = b y) : size b x = size b y := by
  simp [size,group,h]

theorem collected (ne : b x ≠ b y) (h : b v = b x ∨ b v = b y) :
    join b x y v = b x ∧ size (join b x y) v = size b x + size b y := by
  have val : join b x y v = b x := by unfold join;split <;> tauto
  have eq : group (join b x y) v = group b x ∪ group b y := by
    ext z
    rw [mem_union,member,member,member,val]
    unfold join
    split <;> tauto
  have dj : Disjoint (group b x) (group b y) :=
    disjoint_left.mpr (fun _ a d => ne ((member.mp a).symm.trans (member.mp d)))
  exact ⟨val,by rw [size,eq,card_union_of_disjoint dj]; rfl⟩

theorem outside (h : b v ≠ b x) (k : b v ≠ b y) :
    join b x y v = b v ∧ size (join b x y) v = size b v := by
  have val : join b x y v = b v := ite_eq_right k
  have eq : group (join b x y) v = group b v := by
    ext z
    rw [member,member,val,join]
    split
    next u => rw [u]; exact iff_of_false h.symm k.symm
    · rfl
  exact ⟨val,congrArg card eq⟩

omit [Fintype V] in
theorem unchanged (h : b x = b y) : join b x y = b := by
  funext v; unfold join; split <;> grind

end NR53.Union
