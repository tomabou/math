import NR53.ColorWire
import NR53.Sheet
import NR53.BiForm
import NR53.CancelIdentities

/-! Split the selected axes into a rectangular minor and
the common unit columns. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Phys
open Matrix Finset Module Skew Classical
variable {F I V E : Type} [Field F] [Fintype I] [Fintype V] [Fintype E]
  {r p h : ℕ} {A : Mat F r p} {J K : Selection p} {w : Fin p → ℤ}

abbrev Pieces (J : Selection p) (h : ℕ) := (↥J × Bool) ⊕ Fin h
abbrev Places (J : Selection p) (h : ℕ) := Terminal (↥J × Bool) (Fin h)
def freeSlot (J K : Selection p) (h : ℕ) : Pieces (J \ K) h → Places J h
  | .inl (i,b) => .inl (⟨i.val,(mem_sdiff.mp i.property).1⟩,b)
  | .inr j => .inr (j,false)

def tiedSlot (J K : Selection p) (h : ℕ) : Pieces (J ∩ K) h → Places J h
  | .inl (i,b) => .inl (⟨i.val,(mem_inter.mp i.property).1⟩,b)
  | .inr j => .inr (j,true)

def slotMap (J K : Selection p) (h : ℕ) := Sum.elim (freeSlot J K h) (tiedSlot J K h)

def slots (J K : Selection p) (h : ℕ) : Pieces (J \ K) h ⊕ Pieces (J ∩ K) h ≃ Places J h :=
  Equiv.ofBijective (slotMap J K h) (by
    rw [Fintype.bijective_iff_surjective_and_card]
    constructor
    · rintro (⟨i,b⟩|⟨j,(_|_)⟩)
      · by_cases a : i.val ∈ K
        · exact ⟨.inr (.inl (⟨i.val,mem_inter.mpr ⟨i.property,a⟩⟩,b)),rfl⟩
        exact ⟨.inl (.inl (⟨i.val,mem_sdiff.mpr ⟨i.property,a⟩⟩,b)),rfl⟩
      · exact ⟨.inl (.inr j),rfl⟩
      · exact ⟨.inr (.inr j),rfl⟩
    simp only [Places,Pieces,Terminal,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,
      Fintype.card_bool,Fintype.card_fin]
    have := card_sdiff_add_card_inter J K
    omega)

def label (K : Selection p) (h : ℕ) : Places K h → ↥(Extra.encode K (univ : Selection h)) × Bool
  | .inl (i,b) => (⟨Fin.castAdd h i.val,(Extra.mem_first _ _ _).mpr i.property⟩,b)
  | .inr (j,b) => (⟨Fin.natAdd p j,(Extra.mem_last _ _ _).mpr (mem_univ _)⟩,b)

def labels (K : Selection p) (h : ℕ) :
    Places K h ≃ (↥(Extra.encode K (univ : Selection h)) × Bool) :=
  Equiv.ofBijective (label K h) (by
    rw [Fintype.bijective_iff_surjective_and_card]
    constructor
    · rintro ⟨⟨i,v⟩,b⟩
      obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
      cases i with
      | inl j => exact ⟨.inl (⟨j,(Extra.mem_first _ _ _).mp v⟩,b),rfl⟩
      | inr j => exact ⟨.inr (j,b),rfl⟩
    simp only [Places,Terminal,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,
      Fintype.card_bool,Fintype.card_fin,Extra.count,card_univ]
    omega)

def arrange (g : ↥J × Bool ≃ Fin r) (h : ℕ) : Places J h ≃ Fin (r+h+h) :=
  let e : Pieces J h ≃ Fin (r+h) := (g.sumCongr (Equiv.refl _)).trans finSumFinEquiv
  let f : Places J h ≃ Pieces J h ⊕ Fin h :=
    { toFun := fun
        | .inl i => .inl (.inl i)
        | .inr (j,false) => .inl (.inr j)
        | .inr (j,true) => .inr j
      invFun := fun
        | .inl (.inl i) => .inl i
        | .inl (.inr j) => .inr (j,false)
        | .inr j => .inr (j,true)
      left_inv := by rintro (i|⟨j,(_|_)⟩) <;> rfl
      right_inv := by rintro ((i|j)|j) <;> rfl }
  f.trans ((e.sumCongr (Equiv.refl _)).trans finSumFinEquiv)

/-! Readout of the bipartite physical form. The two ordinary
axes of a selected pair become unit columns. Each auxiliary
column gets its own private unit column. -/
section

abbrev Table (F : Type) (p h : ℕ) (V : Type) := FieldBook F (Fin p × Bool) (Fin h) V

def basisSide (J : Selection p) (i : Fin p × Bool) : ℤ := if i.1 ∈ J then 1 else -1
def pairTag (i : Fin p × Bool) := (i.1,false)

def exchanged (J K : Selection p) : Set (Fin p × Bool) :=
  {i | i.1 ∈ J \ K ∨ i.1 ∈ K \ J}

variable {Z : Table F p h V} {v : Fin p × Bool → ℤ} {g : ↥J × Bool ≃ Fin r}

namespace Table

structure Exact (Z : Table F p h V) (A : Mat F r p) (J : Selection p) (w : Fin p → ℤ)
    (v : Fin p × Bool → ℤ) : Prop where
  fits : Z.Fits (basisSide J) v pairTag
  row : ∀ e, Z.side (Z.names.extra e false) = 1
  pairFee : ∀ i, v (i,false) + v (i,true) = if i ∈ J then -(2*w i) else 2*w i
  even : ∀ x, (Z.fee x - Z.cuts.depth x) % 2 = 0
  bases : ∀ K, Z.keepAt (exchanged J K) ↔ CompletePairs A K

def place (Z : Table F p h V) (J : Selection p) : Places J h → V
  | .inl (i,b) => Z.names.first (i.val,b)
  | .inr (j,b) => Z.names.extra j b

def atRow (Z : Table F p h V) (g : ↥J × Bool ≃ Fin r) (i : Fin (r+h+h)) : V :=
  Z.place J ((arrange g h).symm i)

def vector (Z : Table F p h V) (g : ↥J × Bool ≃ Fin r) (y : V) (x : Fin (r+h+h)) :=
  if x.val < r+h then Z.mat (Z.atRow g x) y else 0

def column (Z : Table F p h V) (g : ↥J × Bool ≃ Fin r) (b : Bool) :
    Fin p ⊕ Fin h → Fin (r+h+h) → F
  | .inl i => if a : i ∈ J then Pi.basisFun F (Fin (r+h+h)) (arrange g h (.inl (⟨i,a⟩,b)))
    else Z.vector g (Z.names.first (i,b))
  | .inr e => if b then Pi.basisFun F (Fin (r+h+h)) (Fin.natAdd (r+h) e)
    else Z.vector g (Z.names.extra e true)

def matrix (Z : Table F p h V) (g : ↥J × Bool ≃ Fin r) : Mat F (r+h+h) (p+h) :=
  Matrix.of fun x j => Z.column g j.2 (finSumFinEquiv.symm j.1) x

def dual (Z : Table F p h V) (g : ↥J × Bool ≃ Fin r) : Prices (r+h+h) h where
  price x := -Z.fee (Z.atRow g x)
  side e := univ.filter fun x => Z.atRow g x ∈ Z.cuts.part e
  len := Z.cuts.len

omit [Field F] [Fintype V] in
theorem row_at (i : Places J h) :
    Z.atRow g (arrange g h i) = Z.place J i := by
  rw [atRow,Equiv.symm_apply_apply]

omit [Field F] [Fintype V] in
theorem private_at (j : Fin h) :
    Z.atRow g (Fin.natAdd (r+h) j) = Z.names.extra j true :=
  row_at (Z := Z) (g := g) (.inr (j,true))

end Table

end

end NR53.Phys
