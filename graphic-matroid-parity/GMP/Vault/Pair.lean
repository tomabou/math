import GMP.Vault.Versions
import GMP.Press.Send
import GMP.Panels.Thick.Total
import GMP.Records.Virtual
import GMP.Depth.Feed
import GMP.Console.Choice

/-!
# Two coordinate lookups on the same day

A header supplies the two physical addresses. The tag is
carried unchanged for the final arithmetic on the answers.
-/

namespace GMP.Vault

open GMP.Cost GMP.Panels GMP.Queries GMP.Reduction.ArrayCode
open GMP.Near.Fixed GMP.Structures
open GMP.Tour.History (Data)
open GMP.Panels.Thick (Today Four Query)
open GMP.Panels.Dispatch (Request Keys)

variable {E Y W X Z A : Type} {n m k i j t b d c : ℕ}
  {G : Instance (Fin n) (Fin m)} {x : X} {z : Z}
  {unit : Thick.Device W Data}


open Ranks.Port (result)
open GMP.Console (sheet)
open Tracks (Badge)

abbrev Bundle (F : Thick.Device W Data) := Files (Thick.Kit W F.D) F.Y
abbrev Machine (F : Thick.Device W Data) := Press.Roll W × Bundle F
abbrev State (F : Thick.Device W Data) := Machine F × Records.Tables
abbrev Static (W : Type) := Press.Roll W × Records.Tables
abbrev Header (S : Type) := ℕ × S × Query × Query

variable {S : Type} {F : Thick.Device W Data} {fee : ℕ → ℕ} {u : State F}
  {book : Bundle F} {front : Static W} {a : S} {l r : Query}

def answer (F : Thick.Device W Data) (book : Bundle F) (i : ℕ) (l : Query) : Four :=
  (F.coordinates.run ((book.1,atDate book.2 i),l)).1.2

def Priced (book : Bundle F) (i c : ℕ) :=
  ∀ u, let v := F.coordinates.run ((book.1,atDate book.2 i),u)
    v.1.1 = (book.1,atDate book.2 i) ∧ v.2 ≤ c

def both (F : Thick.Device W Data) (z : Bundle F × Header S) : Run (Bundle F × S × Four × Four) :=
  Cost.bind (frame (consult F.coordinates.run)
    ((z.2.1,z.2.2.1,z.2.2.2.2),z.1,z.2.1,z.2.2.2.1)) fun x =>
  Cost.bind (frame (consult F.coordinates.run)
    ((x.1.2.1,x.2.2),x.2.1,x.1.1,x.1.2.2)) fun y =>
    ret (y.2.1,y.1.1,y.1.2,y.2.2)

theorem both_checked (total : Thick.Total F fee) : Checked Bit (both (S := S) F) := by
  unfold both
  certify_cost [consult_checked total.dates F.coordinates.checked]

theorem price (ok : Priced book i c) (l : Query) :
    result (consult F.coordinates.run (book,i,l)) book (answer F book i l) (c+13) :=
  consult_spec ⟨Prod.ext (ok l).1 rfl,(ok l).2⟩

theorem both_spec (ok : Priced book i c) (a : S) (l r : Query) :
    result (both F (book,i,a,l,r)) book (a,answer F book i l,answer F book i r) (2*c+28) := by
  have x := price ok l
  have y := price ok r
  have := x.2
  have := y.2
  simp only [result,both,Cost.bind,frame,x.1,y.1,ret]
  exact ⟨trivial,by omega⟩

end GMP.Vault
