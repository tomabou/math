import NR15.Contact.Rows

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Contact

open NR53 NR53.Skew NR53.Wedge NR53.Wedge.Spin Matrix Finset NR15.Flag
variable {F : Type} [Field F] [DecidableEq F] {n m r w h k g : ℕ}
  {A C : Matrix (Fin n) (Fin n) F} {X : List (Fin n)} {s : Fin n → Bool}
  {Z : ℕ → Fin n → F} {π : Aux.Table F} {x : Flip.Request F} {i j : Fin n}
  {I : Type*} {δ : ℝ}

structure Labels (A : Matrix (Fin n) (Fin n) F) (s : Fin n → Bool)
    (Z : ℕ → Fin n → F) (π : Aux.Table F) : Prop where
  size : Aux.height π ≤ Aux.width π
  color : ∀ k < Aux.width π, ∀ i, Z k i ≠ 0 → (s i = true ↔ k < Aux.height π)
  left : ∀ i < Aux.height π, ∀ j : Fin n, Aux.left π i j.val = (Z i ᵥ* A) j
  right : ∀ i : Fin n, s i = true → ∀ j < Aux.width π, Aux.right π i.val j = (A *ᵥ Z j) i
  square : ∀ i < Aux.height π, ∀ j < Aux.width π, Aux.square π i j = Z i ⬝ᵥ A *ᵥ Z j

theorem labels (o : ∀ i : Fin n, s i = true ↔ i.val < r) (u : Aux.Stored A r Z π) :
    Labels A s Z π :=
  ⟨u.size,fun i a j v => (o j).trans (u.color i a j v),u.left,
    fun i a => u.right i ((o i).mp a),u.square⟩

abbrev Box (F : Type) := Flip.Request F × Aux.Table F
def total (b : Box F) := b.1.1.1 + Aux.width b.2
def shade (b : Box F) (i : ℕ) :=
  if i < b.1.1.1 then b.1.1.2.1 i else decide (i-b.1.1.1 < Aux.height b.2)
def read (b : Box F) (i j : ℕ) :=
  let n := b.1.1.1
  if i < n then
    if j < n then b.1.1.2.2 i j else Aux.right b.2 i (j-n)
  else if j < n then Aux.left b.2 (i-n) j else Aux.square b.2 (i-n) (j-n)

def colors (b : Box F) := tab false (total b) (shade b)
def amend (b : Box F) : Flip.Request F :=
  ((total b,colors b, selected (total b) (colors b) (read b)),
    tab false b.1.1.1 b.1.2)

def colorsAt (b : Box F) (n : ℕ) (i : Fin (n+Aux.width b.2)) := colors b i.val

theorem old_color (p : Flip.Correct x A s X) (π : Aux.Table F) (i : Fin n) :
    colorsAt (x,π) n (Fin.castAdd _ i) = s i := by
  have h : i.val < total (x,π) := by simp only [total,p.src.size];omega
  change colors (x,π) i.val = _
  rw [colors,tab_in _ _ h,shade]
  simp only [p.src.size,ite_eq_left i.isLt,p.src.color]

theorem new_color (p : Flip.Correct x A s X) (k : Fin (Aux.width π)) :
    colorsAt (x,π) n (Fin.natAdd n k) = decide (k.val < Aux.height π) := by
  have h : n+k.val < total (x,π) := by simp only [total,p.src.size];omega
  change colors (x,π) (n+k.val) = _
  rw [colors,tab_in _ _ h,shade]
  simp [p.src.size]


end NR15.Contact
