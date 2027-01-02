import NR15.Handoff.Strip

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Handoff

open NR53 Matrix Finset NR53.Wedge NR53.Phys NR53.Front NR53.Repair
open NR15.Ridge NR15.Volume NR15.Journal
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d t H N h J u l b k j₀ i₀ : ℕ}
 {i j a : Fin n} {S C U : Set (Fin n)} {g g' : Fin n → Fin n}
 {G K : Matrix (Fin n) (Fin n) F} {x y : Fin n → F} {γ : Fin n → Bool}
 {A B V W : Grid F} {p : Mouth.Scale} {z z' : Cabinet F} {f : Mem Bool} {r : Ids}
 {ι : Type*} {T : ι → ℝ} {δ : ℝ}


open NR53.Contacts.Remap.Trail
def fromRows (r : Ids) (A : Grid F) (k : ℕ) (i : Fin n) := A (r.2 k) i.val
def fromCols (b : ℕ) (r : Ids) (A : Grid F) (K : Matrix (Fin n) (Fin n) F)
    (k : ℕ) (i : Fin n) :=
  if i.val < b then A i.val (r.2 k) else
    if y : r.2 k < n then K i ⟨r.2 k,y⟩ else 0

theorem rowview (r : Ids) (A : Grid F) :
    Mouth.Lists (pull false r n A) n r.1 (fromRows (n:=n) r A) := by
  intro i h k m
  exact get h m

theorem colview (r : Ids) (b : ℕ) (A : Grid F) (K : Matrix (Fin n) (Fin n) F) :
    Mouth.Lists (pull true r b A) b r.1 (fromCols b r A K) := by
  intro i h k m
  rw [get h m,fromCols,ite_eq_left h]
  rfl

theorem Advance.rows (q : Advance S C g g' G) (w : See b S g K A)
    (m : r.2 k = j.val) (y : j ∈ S \ C) (s : i ∈ S) (e : g' j ≠ g' i) (v : j.val < b) :
    (G *ᵥ fromRows r A k) i = transport G K j i := by
  refine q.correct' s y.2 e.symm fun a l d => ?_
  rw [fromRows,m]
  exact w _ y.1 _ l v d.symm

theorem Advance.cols (q : Advance S C g g' G) (w : See b S g K A)
    (m : r.2 k = j.val) (y : j ∈ S \ C) (s : i ∈ S) (e : g' i ≠ g' j) :
    (G *ᵥ fromCols b r A K k) i = transport G K i j := by
  refine q.correct s y.2 e fun a l d => ?_
  rw [fromCols,m,dif_pos j.isLt]
  split
  · exact w _ l _ y.1 (by assumption) d
  rfl


end NR15.Handoff
