import FastLDMI.Global.Finder.Ledger
import FastLDMI.Dell.Product
import FastLDMI.Global.Finder.Removed

/-! # Recovering the old unmarked chains through the true physical output -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Finder
open Polar Arbor
noncomputable section

namespace Path
open Stability FastLDMI.Motion Isle
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P Q : Arbor.Input V K} {h i j k : V} {L M N : Matrix V V K}
    {C D E : Finset V} {q : V → ℤ} {f : V → K} {x y z : Store V K}
    {d : FastLDMI.Motion.Decision V K} {a : V → Twig V K} {b : Bed V K} {u l p : ℤ}
    {τ : Twig V K} {n r A : ℕ}
open Meter

def Bound (n r : ℕ) (x y : Store V K) (D : Finset V) :=
  (n:ℤ)^2 * openings D univ x y ≤ 4*(n:ℤ)^3*D.card +
    (value n (n^2) r univ x - value n (n^2) r univ y)

theorem spent (a : Dell.Converted n D P Q x y L N) (r : ℕ) : Bound n r x y D := by
  classical
  apply collected a.shift
  obtain ⟨F,Z,Y,rfl,c,w⟩ := a.audit
  have u := joined_expend c (D:=D) (n:=n) (fun j g => w j g)
  rw [Small.start,Dell.all_expand] at u
  exact u

def Reused (D : Finset V) (x z : Store V K) :=
  (∀ i j, x.m i = x.m j ↔ z.m i = z.m j) ∧ Quiet.AllAt D All x.toBed x.nodes z

def Transfer (n r : ℕ) (D : Finset V) (x y : Store V K) :=
  ∃ z, Reused D x z ∧ Bound n r z y D ∧
    value n (n^2) r univ z ≤ value n (n^2) r univ x

end Path

end
end FastLDMI.Global.Finder
