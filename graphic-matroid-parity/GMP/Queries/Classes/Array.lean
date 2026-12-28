import GMP.Queries.Classes.Correct

/-!
# Looking up the two rows in an actual array

The width and the array are threaded through the program as
owned state. The logical table is read only at the slot being
changed.
-/

namespace GMP.Queries.Classes

open GMP.Cost GMP.Structures.Mutations Keys.Index
open Anchor (Item)
open Keys (Bit)

abbrev InfoTable (R : Type) := ℕ × Array (Duo R)
abbrev Store (R S : Type) := InfoTable R × S

variable {R S : Type} {b n c : ℕ} {p : Handler (Row (Item R)) S}
  {A : Account (Row (Item R)) S} {a : Array (Duo R)}

def blank (r : R) : Duo R := (0,r,r)

def table (r : R) (a : Array (Duo R)) : Table R :=
  fun i => (a[i]?).getD (blank r)

def load (r : R) : Read R (Store R S) :=
  fun s => Cost.bind (Cost.read s.1.1.2 s.2 (blank r)) fun v => ret (s.1,s.1.1.1,v)

def wrap (p : Handler (Row (Item R)) S) : Handler (Row (Item R)) (Store R S) :=
  fun s => frame p (s.1.1,s.1.2,s.2)

def edit (r : R) (p : Handler (Row (Item R)) S) := listener (load r) (wrap p)

theorem load_checked (e : Scalar Bit R) (r : R) :
    Checked Bit (load (S := S) r) := by
  certify_cost

theorem wrap_checked (h : Checked Bit p) : Checked Bit (wrap p) := by certify_cost

theorem edit_checked (e : Scalar Bit R) (h : Checked Bit p) (r : R) :
    Checked Bit (edit r p) := listener_checked e (load_checked e _) (wrap_checked h)

def fixed (b : ℕ) (a : Array (Duo R)) (A : Account (Row (Item R)) S) :
    Account (Row (Item R)) (Store R S) := fun s x k => s.1 = (b,a) ∧ A s.2 x k

def holds (r : R) (b : ℕ) (a : Array (Duo R)) (A : Account (Row (Item R)) S) :=
  listed b (table r a) (fixed b a A)

theorem wrap_funded (h : Funded p (Legal n) A c) (b : ℕ) (a : Array (Duo R)) :
    Funded (wrap p) (Legal n) (fixed b a A) c := by
  refine ⟨h.smaller,?_⟩
  intro s v y op k start l t ok
  obtain ⟨j,act,pay⟩ := h.change start.2 l t ok
  exact ⟨j,⟨start.1,act⟩,pay⟩

def cost (b c : ℕ) := 2+tariff b c+1

theorem edit_funded (h : Funded p (Legal (n*(2*b))) A c) (r : R) (a : Array (Duo R)) :
    Funded (edit r p) (Legal n) (holds r b a A) (cost b c) := by
  apply funded (a := 2) _ (wrap_funded h b a)
  intro s v k active i _
  simp only [load,Cost.bind,Cost.read,ret,active.1]
  exact ⟨rfl,le_rfl⟩

end GMP.Queries.Classes
