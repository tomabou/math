import Rank2.Forest.Coefficient
import Rank2.Forest.Path

/-! Primitive conditions for retaining terminal and forest certificates. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Circuit
open Internal Duo

variable {m : ℕ} {J T K : Type} [Field K]
    {P : Palette m J T K} {i j : Fin m} {p q : Line m} {c d : J}

def entry (p : Line m) (c : J) : Sum (Key m J T) := Sum.var (.terminal p c)

def minor (p q : Line m) (c d : J) : Sum (Key m J T) :=
  entry p c * entry q d - entry p d * entry q c

def outward (c d : J) (i j : Fin m) (next : Bool) : Sum (Key m J T) :=
  cross (terminal i c) (if next then Tag.path₂ d i j j else Tag.path₁ d i j)

def edge (c : J) (i j : Fin m) : Sum (Key m J T) := outward c c i j false

@[simp] theorem entry_value : (entry p c).value P.read = P.R p c := by
  rw [entry,Sum.value_var]; rfl

@[simp] theorem minor_value :
    (minor p q c d).value P.read = minor2 (probe P c) (probe P d) p q := by
  rw [minor,Sum.value_sub,Sum.value_mul,Sum.value_mul,entry_value,entry_value,entry_value,
    entry_value]
  rfl

@[simp] theorem outward_a :
    (outward c d i j false).value P.read =
      wedge (Internal.col (probe P c) i) (Internal.block P.C i j * Internal.col (probe P d) j) := by
  simp only [outward,Bool.false_eq_true,↓reduceIte,cross_value,col_terminal,
    Tag.path₁,Duo.col_apply]

@[simp] theorem outward_b :
    (outward c d i j true).value P.read =
      wedge (Internal.col (probe P c) i)
        (Internal.block P.C i j * (Internal.block P.C j j * Internal.col (probe P d) j)) := by
  simp only [outward,↓reduceIte,cross_value,col_terminal,Tag.path₂,Tag.path₁,Duo.col_apply]

@[simp] theorem edge_value : (edge c i j).value P.read = orient P.C (probe P c) i j :=
  outward_a

theorem exterior_iff : Exterior P.C (probe P) i j ↔
    ∃ c d next, (outward c d i j next).value P.read ≠ 0 := by
  constructor
  · rintro (⟨c,d,h⟩|⟨c,d,h⟩)
    · exact ⟨c,d,false,by rw [outward_a]; exact h⟩
    · exact ⟨c,d,true,by rw [outward_b]; exact h⟩
  · rintro ⟨c,d,(_|_),h⟩
    · exact Or.inl ⟨c,d,by rw [outward_a] at h; exact h⟩
    · exact Or.inr ⟨c,d,by rw [outward_b] at h; exact h⟩

@[simp] theorem entry_weight : (entry (T := T) p c).weight = 3 := rfl

theorem minor_weight : (minor (T := T) p q c d).weight ≤ 18 := by
  rw [minor,Sum.weight_sub]
  exact Nat.add_le_add (Sum.weight_mul ..) (Sum.weight_mul ..)

theorem outward_weight (next : Bool) : (outward (T := T) c d i j next).weight ≤ 648 := by
  cases next
  · exact ((terminal_budget i c).cross (Tag.path₁_budget d i j)).trans (by decide)
  · exact (terminal_budget i c).cross (Tag.path₂_budget d i j j)

theorem edge_weight : (edge (T := T) c i j).weight ≤ 108 :=
  (terminal_budget i c).cross (Tag.path₁_budget c i j)

def localExpr (z : Fin m → KeyVec m J T) (c : J) (i j : Fin m) (u : Tag) :=
  dot (z i) (Tag.west c i j u) + dot (z j) (Tag.east c i j u)

theorem localExpr_value {a : Left m K} {z : Fin m → KeyVec m J T} (u : Tag)
    (hi : Duo.row P.read (z i) = Internal.row a i)
    (hj : Duo.row P.read (z j) = Internal.row a j) :
    (localExpr z c i j u).value P.read = Tag.coeff a P.C (probe P c) i j u := by
  rw [localExpr,Sum.value_add,dot_value,dot_value,hi,hj,Tag.decompose]

theorem localExpr_weight {z : Fin m → KeyVec m J T} {n : ℕ} (u : Tag)
    (hi : Budget (z i) n) (hj : Budget (z j) n) :
    (localExpr z c i j u).weight ≤ 7776*n := by
  rw [localExpr,Sum.weight_add]
  exact (Nat.add_le_add (hi.dot (Tag.west_budget c i j u))
    (hj.dot (Tag.east_budget c i j u))).trans_eq (by ring)

end Rank2.Forest.Circuit
