import NR15.Run.Output
import NR15.Run.Iterate
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Run
open NR53
variable {F X Y Z : Type} [Field F] [DecidableEq F] {I : Type*}
  {x x' : X} {y : Y} {z : Z} {c d b t : ℝ} {k n : ℕ}


namespace Flow
variable {S W U : Type} {B : ℕ} {K ρ : ℝ} {f : X → Bool} {idle : X} {nilY : Y}

/-- Uniform scalar code for a transducer. The step budget is a logical
function and is never passed in as an auxiliary input. -/
structure Gear (F S X Y : Type) [Field F] [DecidableEq F] where
  need : S → Bool
  ready : Fixed F need
  update : S × X → (S × ℕ) × Y
  limit : S × X → ℕ
  pay : Quick F limit update
  write : Print S X Y
  issue : Bill F write

namespace Gear
variable {g : Gear F S X Y} {b : Gear F W X Y} {c₀ : Gear F U X Y}
  {s u v : S} {i : ℕ} {r : Option X} {xs ys : List X}
  {e : Setting S X Y}

def cmd (g : Gear F S X Y) (idle : X) : Command S X Y := fun a z t =>
  let v := (a.1,if g.need a.1 then a.2 else idle)
  g.update v = z ∧ (g.limit v:ℝ)+1 ≤ t

theorem command (h : Fixed F (fun _ : S => idle)) :
    Bill F (g.cmd idle) := by
  apply Bill.uniform
  intro I a b T r
  let f : S × X → S × X := fun a => (a.1,if g.need a.1 then a.2 else idle)
  have t := Fixed.var (F:=F) (X:=S × X)
  have w : Fixed F f := t.fst.pair ((t.fst.seq g.ready).branch t.snd (t.fst.seq h))
  have p : Budget T := fun i => le_trans (le_add_of_nonneg_left (Nat.cast_nonneg _)) (r i).2
  exact ((w.paid _ p).seq ((Paid.pull g.pay (fun i => f (a i))).mono
    fun i => (r i).2)).congr fun i => (r i).1

def step (g : Gear F S X Y) (e : Setting S X Y) (idle : X) : Act S X :=
  fun a r x b i => g.need a = r.isSome ∧
    ∃ y, g.update (a,r.getD idle) = ((b,i),y) ∧ e.label y = x

structure Sound (g : Gear F S X Y) (e : Setting S X Y) (f : X → Bool)
    (idle : X) (nilY : Y) (n B : ℕ) (K ρ : ℝ) : Prop where
  pos : 0 < B
  base : (B:ℝ) ≤ K
  fee : 0 ≤ ρ
  low : 1 ≤ e.start
  none : f idle = false ∧ e.good nilY ∧ e.label nilY = idle ∧ 1+e.price nilY ≤ e.cost
  cells : ∀ y, e.good y → 0 ≤ e.price y
  enough : e.cap * ρ + B*e.cost + e.start ≤ K
  first : n = 0 → ∀ s, e.ok s → g.need s = false
  valid : ∀ s, e.ok s → ∀ x,
    let a := g.update (s,x)
    e.ok a.1.1 ∧ a.1.2 ≤ e.cap ∧ e.good a.2 ∧
    (g.limit (s,x):ℝ)+1+e.price a.2 ≤ e.cost + ((a.1.2:ℝ)+1-(pull (g.need s):ℝ))*ρ
  print : ∀ s, e.ok s → ∀ l, (∀ y ∈ l, e.good y) → List.length l = B →
    ∀ t, e.start + load e.price l ≤ t →
    ∃ out, Shows out (l.map e.label) ∧ ∀ d, Shows d l → g.write ((B,s),d) out t

end Gear
end Flow

end NR15.Run
