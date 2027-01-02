import NR15.Chain.Input

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chain

open NR53 Front Wedge Phys Repair NR15.Bank NR15.Ridge NR15.Handoff
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n b H N h J i k l m o t d R Q : ℕ}
 {a a₀ a₁ a₂ : Old F n} {b₀ b₁ b₂ : New F n} {z z' : Cabinet F}
 {p : Mouth.Scale} {S E U : Set (Fin n)} {χ : Fin n → Bool}
 {f : Mem Bool} {v w A V : Grid F} {m₀ m₁ m₂ : Mem ℕ}
 {G G₁ G₂ : Matrix (Fin n) (Fin n) F}
 {X : Type} {goal : Actual.Middle.Target F X n} {r : Actual.Middle.Layer F n}
 {ι : Type*} {T : ι → ℝ} {δ c₀ c₁ c₂ : ℝ} {book : Mem Page}
 {L L₁ L₂ L₃ : List (Stroke F n)}
 {κ : Spin.Archive F (Fin n)} {X₀ : List (Fin n)} {c : Deck F n} {σ : Fin n → ℤ}
variable {x : Task F} {y y₁ y₂ : Answer F} {s : Call F} {W : ℕ → Fin n → F}


def report (x : Task F) (y : Answer F) :=
  request x.1.1.1.1 (axes x) y.2 x.1.1.1.2 x.2.1 y.1.1 y.1.2

def diff (n : ℕ) (f g : Mem Bool) := tab false n fun i => f i && !g i
def added (x : Task F) := diff (axes x) (mask x (start x)) (mask x (start x + split x))

def changes (x : Task F) (y : Answer F) : Batch F :=
  batch (report x y) (dark x) (added x) x.2.2.1 (Repair.printed y.1.1).2.2.1

def segment (x : Task F) := stripe x.2.2.2 (axes x) x.1.2.2 (split x)

def next (x : Task F) (y : Answer F) : Task F :=
  ((x.1.1,(start x,split x),0),y.1.1,Handoff.cross (changes x y),
    Handoff.use (report x y) (axes x) (split x) (segment x))

structure Send (δ : ℝ) (w : Task F × Answer F) (z : Task F) (v : ℝ) : Prop where
  out : z = next w.1 w.2
  contacts : Handoff.Ready δ (changes w.1 w.2) v
  asks : Journal.PaidAt δ (ask (report w.1 w.2) (axes w.1) (split w.1) (segment w.1)) v
  num : (split w.1:ℝ) ≤ v
  size : (axes w.1:ℝ)*(split w.1) ≤ v

def Tree (δ : ℝ) := Bisect.Tree (test (F:=F)) bottom Leaf (Send δ) Join
def Result (δ : ℝ) : Run.Row (Task F) (Answer F) := fun x y t =>
  Tree δ (F:=F) ⟨x,y,size x,t⟩


end NR15.Chain
