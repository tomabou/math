import Rank2.Forest.Archive
import Rank2.Forest.Serial
import Rank2.Online.Address

/-! Common primitive searches used at dense boundaries and on thin
panels. The index of a nonzero entry is an explicit finite label. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Circuit Space

variable {A : Wire} {I J K : Type} [Field K] [DecidableEq K]
    {m w h : ℕ} {g : Gauge K} {x : A K}
    {b : Right m K} {M : Matrix (Line m) J K}
    {a : Bank A (Line m) Unit} {z : Bank A (Line m) J}

def ratioCell (a : Bank A (Line m) Unit) (z : Bank A (Line m) J)
    (p i : Line m) (j : J) : Code A Scalar :=
  .sub (.mul (a p ()) (z i j)) (.mul (a i ()) (z p j))

theorem ratio_read (ha : Delivers g a x b w h) (hz : Delivers g z x M w h)
    (p i : Line m) (j : J) :
    Gives g (ratioCell a z p i j) x (residual b p M i j) (4*w+3) (4*h+7) := by
  rw [residual_apply]
  exact (((ha p ()).mul (hz i j)).sub ((ha i ()).mul (hz p j))).weaken
    (by omega) (by omega)

def contrast (a : Bank A (Line m) Unit) (z : Bank A (Line m) J)
    (p i : Line m) : Bank A Unit J := fun _ j => ratioCell a z p i j

theorem contrasted (ha : Delivers g a x b w h) (hz : Delivers g z x M w h)
    (p i : Line m) :
    Delivers g (contrast a z p i) x (detector b p i*M) (4*w+3) (4*h+7) := by
  rintro ⟨⟩ j
  rw [detector_apply]
  exact ratio_read ha hz p i j

variable [Fintype I] {c : I → Code A Scalar} {f : I → K}

def examine (c : I → Code A Scalar) : Select A (Option I) :=
  Flow.first (fun i => Branch.nz (c i)) Finset.univ.toList

def Examined (f : I → K) : Option I → Prop
  | none => ∀ i, f i = 0
  | some i => f i ≠ 0

theorem examined (hp : ∀ i, Gives g (c i) x (f i) w h) :
    Selects g (examine c) x (Examined f) (Fintype.card I*(w+4)) h := by
  have he := Selects.first
    (q := fun i => Branch.nz (c i))
    (F := fun i => decide (f i ≠ 0)) (l := Finset.univ.toList)
    (fun i _ => Branch.nz_meets (hp i))
  rw [Finset.length_toList,Finset.card_univ] at he
  refine he.change ?_
  rintro (_|i) hi
  · exact fun j => not_not.mp (of_decide_eq_false (hi j (by simp)))
  · rw [Examined]
    exact of_decide_eq_true hi.2

abbrev WithinLine (B : Support m) := Members B × Fin 2

def coord {B : Support m} (i : WithinLine B) : Line m := (i.1.val,i.2)

theorem coord_size (B : Support m) : Fintype.card (WithinLine B) = count B*2 := by
  unfold WithinLine Members count
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_subtype]


def columnKey (l : Line m) := Online.Address.key l

def roll (e : I → Line m) (v : J → ℕ) :=
  Sum.elim (columnKey ∘ e) (fun i => 2*m+v i)

variable [Fintype J]

def examineGrid (r : I → ℕ) (s : J → ℕ) (c : I × J → Code A Scalar) :
    Select A (Option (I × J)) :=
  Flow.first (fun i => Branch.nz (c i)) ((serial r) ×ˢ (serial s))

theorem examined_grid {c : I × J → Code A Scalar} {f : I × J → K}
    (r : I → ℕ) (s : J → ℕ) (hp : ∀ i, Gives g (c i) x (f i) w h) :
    Selects g (examineGrid r s c) x (Examined f) (Fintype.card (I × J)*(w+4)) h := by

  have he := Selects.first
    (q := fun i => Branch.nz (c i))
    (F := fun i => decide (f i ≠ 0)) (l := (serial r) ×ˢ (serial s))
    (fun i _ => Branch.nz_meets (hp i))
  rw [List.length_product,serial_length,serial_length,← Fintype.card_prod] at he
  refine he.change ?_
  rintro (_|i) hi
  · exact fun j => not_not.mp (of_decide_eq_false (hi j
      (List.mem_product.mpr ⟨belongs r j.1,belongs s j.2⟩)))
  · rw [Examined]
    exact of_decide_eq_true hi.2

end Rank2.Forest
