import GMP.Refresh.Kernel
import GMP.Tour.Canonical
import GMP.Time.Search.Apply

/-!
# One fixed ground set through a sequence of exchanges

The original input positions and the initial completion remain
available even after they leave the tree. The other singleton and
dummy names are padded by zero columns at all times.
-/

namespace GMP.Refresh

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open UMP UMP.Augment UMP.Cover

variable {n m : ℕ} {G : Instance (Fin n) (Fin m)}
  {s t : UMP.Selection m} {Z W : Finset (Fin n)} {x y : Node n m}

def Ground (Z : Finset (Fin n)) : Node n m → Prop
  | .inl _ => True
  | .inr (.inl i) => i ∈ Z
  | .inr (.inr _) => False

def chosen (s : UMP.Selection m) (W : Finset (Fin n)) : Node n m → Bool
  | .inl (i,_) => decide (i ∈ s)
  | .inr (.inl i) => decide (i ∈ W)
  | .inr (.inr _) => false

def edgeNo (x : Node n m) := num x - 1

def onTree (s : UMP.Selection m) (W : Finset (Fin n)) (j : ℕ) :=
  chosen s W (Names.decode n m (j+1))

def node (s : UMP.Selection m) (W : Finset (Fin n)) :
    UMP.Dictionary.Index s W → Node n m
  | .inl (i,b) => .inl (i.val,b)
  | .inr i => .inr (.inl i.val)

def columnsAt (G : Instance (Fin n) (Fin m)) (Z : Finset (Fin n)) :
    Node n m → Greedy.Vector n
  | .inl e => G.incidence e
  | .inr (.inl i) => if i ∈ Z then Pi.single i 1 else 0
  | .inr (.inr _) => 0

theorem edgeNo_num (x : Node n m) : edgeNo x + 1 = num x := Nat.sub_add_cancel (positive x)

@[simp] theorem onTree_at (x : Node n m) : onTree s W (edgeNo x) = chosen s W x := by
  rw [onTree,edgeNo_num,decode_num]

@[simp] theorem input_at (e : Tree.Edge m) :
    edgeNo (Sum.inl e : Node n m) = Tree.slot e := by simp [edgeNo,num,Tree.inputId,Tree.slot]

@[simp] theorem root_at (i : Fin n) :
    edgeNo (Sum.inr (Sum.inl i) : Node n m) = Tour.rootSlot m i := by
  simp [edgeNo,num,Tree.rootId,Tour.rootSlot]

@[simp] theorem edgeNo_node (i : UMP.Dictionary.Index s W) :
    edgeNo (node s W i) = Tour.canonicalName s W i := by
  rcases i with ⟨i,b⟩|i <;> simp [Tour.canonicalName,node]

theorem node_inj (s : UMP.Selection m) (W : Finset (Fin n)) :
    Function.Injective (node s W) := by
  intro i j eq
  apply Tour.canonicalName_inj s W
  rw [← edgeNo_node,eq,edgeNo_node]

theorem selected (x : Node n m) : chosen s W x = true ↔ x ∈ Set.range (node s W) := by
  constructor
  · rcases x with ⟨i,b⟩|i|q
    · exact fun h => ⟨.inl (⟨i,of_decide_eq_true h⟩,b),rfl⟩
    · exact fun h => ⟨.inr ⟨i,of_decide_eq_true h⟩,rfl⟩
    exact fun h => by cases h
  rintro ⟨⟨i,b⟩|i,rfl⟩ <;> simp [node,chosen]

theorem Ground.bound (a : Ground Z x) : edgeNo x < 2*m+n := by
  rcases x with e|i|q
  · rw [input_at]
    exact (Tree.slot_lt _).trans_le (Nat.le_add_right _ _)
  · rw [root_at,Tour.rootSlot]
    exact Nat.add_lt_add_left i.isLt _
  cases a

theorem Ground.column (a : Ground Z x) : columnsAt G Z x = Tour.column G (edgeNo x) := by
  rcases x with e|i|q
  · rw [input_at,Tour.column_input]; rfl
  · rw [root_at,Tour.column_completion,columnsAt,ite_eq_left (show i ∈ Z from a)]
  cases a

theorem chosen_ground (sub : W ⊆ Z) (on : chosen s W x = true) : Ground Z x := by
  rcases x with e|i|q
  · trivial
  · exact sub (show i ∈ W from of_decide_eq_true on)
  cases on

theorem columns_node (sub : W ⊆ Z) (b : Completed G.matrix s W) (i : UMP.Dictionary.Index s W) :
    columnsAt G Z (node s W i) = b.basis i := by
  rw [b.basis_apply]
  rcases i with ⟨i,e⟩|i
  · rfl
  rw [node,columnsAt,ite_eq_left (sub i.property)]
  rfl

end GMP.Refresh
