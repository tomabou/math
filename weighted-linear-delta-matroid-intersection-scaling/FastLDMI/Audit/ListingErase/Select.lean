import FastLDMI.Audit.ListingErase.Book

/-! # The same operand table for every input size

The equality is for the whole book and so also for every service that
can be selected from it, even though the operand type depends on that
service. It does not rely on the validity of an input matrix. -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Audit.ListingErase
open Scaling Global Numeric Numeric.Machine Numeric.Dynamic Subcalls ChoiceErase
noncomputable section
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 360000
set_option maxRecDepth 3400
set_option linter.unusedSectionVars false

variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

open Concrete Spiral Tier.Emit
variable [Field K] [DecidableEq K] {data : Label m i} {b : ℕ}

variable {g : Hardware} (v : g.Valid)

def install (P : Program) (h : Geometry m i N u data) (s : Margin.Settings) :
    Book (P.controller h s (directBuild v K N m i u data h).1) := by
  rw [directBuild,Nat.strongRecOn_eq]
  exact mount v P h s _

theorem install_eq (P : Program) (h : Geometry m i N u data) (s : Margin.Settings) :
    install (K:=K) v P h s = Book.installed v P h s := by
  unfold install
  simp only [mount,routes_eq,stages_eq]
  rfl

def chosen (K : Type) [Field K] [DecidableEq K] (n x y : ℕ) :
    Book ((directProgram g v).selected K n x y) :=
  install v (directProgram g v) (Global.shape _ (prepareDims_chosen v.positive n x y))
    (prepareDims g.degree n x y).out

theorem chosen_eq (K : Type) [Field K] [DecidableEq K] (n x y : ℕ) :
    chosen v K n x y = Book.selected v K n x y := by
  rw [chosen,install_eq]
  rfl

open Blocking.Tree.BandInput.Swift (Reader)
variable {ω : Reader} {q : TS2.Plant.Code} {h : q.Valid}

def clockBook (a : Settings ω q h) (K : Type) [Field K] [DecidableEq K] (n x y : ℕ) :
    Book ((directProgram (a.val.fill ω q h) a.property).selected K n x y) :=
  chosen a.property K n x y

theorem clockBook_eq (a : Settings ω q h) (K : Type) [Field K] [DecidableEq K] (n x y : ℕ) :
    clockBook a K n x y = Book.compiledBook a K n x y :=
  chosen_eq a.property K n x y

end
end FastLDMI.Audit.ListingErase
