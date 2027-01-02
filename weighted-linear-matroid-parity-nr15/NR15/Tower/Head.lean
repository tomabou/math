import NR15.Tower.Siblings

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tower

open NR53 NR53.Front Skew Skew.Hubs Wedge Spin Phys Reader Collect
open NR15.Ridge NR15.Crown
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l m w r e o t u : ℕ}
  {i j x : Fin n} {a b : Fin n → Fin n} {h : Fin n → Pile F}
  {p s π : Fin n → ℤ} {L S : Set (Fin n)}
  {d : Plate F n} {P : FamilyOut F (Fin n)} {T : Fin n → FamilyOut F (Fin n)}
  {b₀ b₁ b₂ b₃ : Replace.Packet F} {z : Roll.Layer F}
  {c : Deck F n} {κ : Archive F (Fin n)} {f : ℕ → ℕ}

abbrev child (d : Plate F n) : Deck F n := ⟨d.pin,d.old⟩


structure Node (a : Fin n → Fin n) (j : Fin n) (d : Plate F n) (s : Fin n → ℤ)
    (h : Fin n → Pile F) (P : FamilyOut F (Fin n)) : Prop where
  old : d.Points h (part a j)
  inside : d.Inside s j (part a j) P
  shelves : ∀ k ∈ centers d.pin (part a j), Shelf s d.price d.old k (d.cell k) (d.parts k)
  typed : ∀ i ∈ part a j, TrueDepth (h i)

namespace Node
variable (v : Node a j d s h P)
include v

theorem height (e : a i = j) :
    high (⟨a,h⟩ : Deck F n) i = high (child d) i + 1 := size_step v.old e

theorem tip_eq (e : a i = j) (y : l ≤ high (child d) i) :
    Ridge.tip (⟨a,h⟩ : Deck F n) (l+1) i = Ridge.tip (child d) l i :=
  head_step (v.old.from_old i e) (v.old.head i e) y _ _

theorem old_tip (e : a i = j) (y : l ≤ high (child d) i) :
    let k := Ridge.tip (child d) l i
    d.pin k = d.pin i ∧ a k = j ∧ (l < high (child d) i → l < high (child d) k) := by
  have w := v.inside.child i e
  have b := Ridge.shelf (v.shelves _ w)
    (fun x g => prior v.typed v.old _ (v.inside.subset _ w g)) (i:=i) rfl (d:=l) y
  exact ⟨b.1,v.inside.subset _ w b.1,fun m => (b.2.2.2 m).1⟩

theorem time_eq (e : a i = j) (y : l < high (child d) i) :
    Ridge.duration (h i) (l+1) = Ridge.duration (d.old i) l := by
  cases l with
  | zero => exact (v.old.from_old i e).len.symm
  | succ l =>
    rw [Ridge.duration,cell_step (v.old.from_old _ e) (show l < (d.old i).2.1 from
      Nat.lt_of_succ_lt y)]
    rfl

theorem quote_eq (e : a i = j) (y : l < high (child d) i) :
    base (⟨a,h⟩ : Deck F n) π (l+1) (Ridge.tip (⟨a,h⟩ : Deck F n) (l+1) i) =
      base (child d) π l (Ridge.tip (child d) l i) := by
  obtain ⟨_,q,o⟩ := v.old_tip e y.le
  rw [v.tip_eq e y.le]
  simp only [base,child,cached]
  rw [cell_step (v.old.from_old _ q) (o y)]

end Node


end NR15.Tower
