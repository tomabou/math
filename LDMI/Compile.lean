import LDMI.LabelsCode

/-! End-to-end code generator for the public input representation.
Only the index counts determine the program. In particular the input
matrices, the twists and the weight vector are runtime arguments. -/
namespace LDMI
open Reduction
variable {K W E B : Type} [Field K] [DecidableEq K] [Field W] [LinearOrder W]
  {m : Scale K W} {x y n : ℕ}
set_option synthInstance.maxSize 1200
set_option maxHeartbeats 800000

namespace Compile
open Prog
variable [DecidableEq E] [DecidableEq B] [Fintype E] [Fintype B]
  (v : Grid m E (Fin x) (Fin y) B)

def matrix : Prog m 2 7200
    (fun I : Input E (Fin x) (Fin y) K W => (supply B I).M) := by
  let Γ := Input E (Fin x) (Fin y) K W
  let z := arg m Γ
  let left := (z.leftMat.pair (leftTwist v)).seq (side v.pub v.l v.sx)
  let right := (z.rightMat.pair (rightTwist v)).seq (side v.pub v.r v.sy)
  let two := (left.pair right).seq (blockSum v.sx v.sy v.sides)
  let main := (two.pair (stairMatrix v.dummy Γ)).seq (blockSum v.sides v.dummy v.main)
  let U := (B ⊕ B) ⊕ (B ⊕ B)
  let blank := ((Prog.zero m ((Γ × U) × U)).tab v.aux).tab v.aux
  exact ((main.pair blank).seq (blockSum v.main v.aux v.all)).fit _ _

def transform : Prog m 2 15000
    (fun I : Input E (Fin x) (Fin y) K W => supply B I) :=
  (mkProblem (frame v) (matrix v) (prices v)).fit _ _

def firstSlot (m : Scale K W) (n x y : ℕ) (Γ : Type) :
    Prog m 0 18 (fun _ : Γ => firstPosition n x y) := by
  let B := Fin (slots n x y)
  let basis := Prog.first m Γ (12*(n+x+y))
  exact ((basis.left B).left (B ⊕ B)).right (Main (Fin n) (Fin x) (Fin y))

end Compile

/-- Pure value specification of the particular deterministic procedure. -/
def compute (I : Instance n x y K W) : Result n x y :=
  Reduction.compute (Fin (slots n x y)) I (grid K W n x y).all.sweep (firstPosition n x y)

/-- The generated program, with certified bounds on its syntax. -/
def program (K W : Type) [Field K] [DecidableEq K] [Field W] [LinearOrder W] (n x y : ℕ) :
    Prog (scale K W n x y) 5 1500000 (fun I : Instance n x y K W => compute I) := by
  let Γ := Instance n x y K W
  let v := grid K W n x y
  let s := scale K W n x y
  let args := (Compile.firstSlot s n x y Γ).pair ((Compile.transform v).pair (Compile.duplicates v Γ))
  let run := args.seq (Compile.solve v.all (loop_size K W n x y))
  exact (((Prog.arg s Γ).pair run).seq (Compile.answer v)).fit _ _

theorem compute_spec [IsStrictOrderedRing W] (I : Instance n x y K W) (h : I.Good) :
    I.Spec (compute I) := by
  apply Reduction.compute_spec _ _ _ _ _ h
  simp only [Fintype.card_fin,slots]
  omega

/- Keep automatic unification from expanding the whole solver when only
its type is needed. Their defining equations remain available. -/
attribute [irreducible] compute program

end LDMI
