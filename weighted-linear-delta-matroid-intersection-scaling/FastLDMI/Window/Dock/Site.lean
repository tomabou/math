import FastLDMI.Window.Dock.Inverse

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Dock
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)

open Distance Numeric Numeric.Dispatch Ferry
variable {T V W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq W]
  {B : Numeric.Tree T W} {D : MatrixD V W} {w : W}
  {Q : Arbor.Input V K} {P : Book V K} {Y : Bin V K}
  {s t : Finset V} {x y z : Store V K} {M H : Polar.Change V K}
  {X A L : Matrix V V K} {v : Axis V} {i j k : V}
  {u l c θ : ℤ} {n d N κ : ℕ} {R : V → Prop}
  {F : Decision V K} {β : MM.Bank} {ε γ : ℝ}

variable {a : W → ℕ} {r p : ℕ}

def wait (w : W) (r : ℕ) := duration {w} r

@[simp] theorem same (w : W) (r : ℕ) : wait w r w = r := by simp [wait,duration]

@[simp] theorem wait_zero (w : W) : wait w 0 = 0 := duration_zero _

theorem wait_add (w : W) (r p : ℕ) : wait w r + wait w p = wait w (r+p) := duration_add ..

theorem wait_le (h : r ≤ p) (w : W) : wait w r ≤ wait w p := duration_le h

theorem base {v : W} (k : B.Shape) (h : w ∈ B.verts)
    (l₀ : ∀ j ∈ B.incident w, r ≤ B.len j) (b : v ∈ B.verts) (t : v ≠ w) :
    r ≤ B.metric v w := by
  obtain ⟨j,⟨p,q,z⟩,_⟩ := k.route _ h _ b t.symm
  have m := l₀ j ((B.mem_incident _ _).mpr ⟨p,q⟩)
  rw [Tree.metric,←sum_erase_add _ _ p,if_pos (show B.split j v w from Ne.symm z)]
  omega

theorem shield (k : B.Shape) (h : w ∈ B.verts) (b : ∀ j ∈ B.incident w, r ≤ B.len j)
    (v : ℕ) : min r (a w) ≤ project B (wait w v) a w + v := by
  obtain ⟨y,e,z⟩ := project_eq (wait w v) a w k.nonempty
  by_cases d : y = w
  · rw [z,d,same];omega
  have d₀ : ∀ j ∈ (B.shorten (wait w v)).incident w, r-v ≤ (B.shorten (wait w v)).len j := by
    intro j s
    obtain ⟨p,q⟩ := (B.mem_incident _ _).mp s
    have f := k.colored _ p
    have x := b j s
    change r-v ≤ B.len j - (wait w v (B.src j)+wait w v (B.dst j))
    have n : B.src j ≠ B.dst j := fun y => f (congrArg _ y)
    rcases q with h|h <;> simp [wait,duration,←h,n,n.symm] <;> omega
  have t := base (k.shorten _) h d₀ e d
  omega

theorem waiting (q : B.Legal (wait w r)) :
    ∀ j ∈ B.incident w, r ≤ B.len j := by
  intro j t
  obtain ⟨v,p⟩ := (B.mem_incident _ _).mp t
  have u := q _ v
  rcases p with e|e <;> rw [e,same] at u <;> omega

structure Port (B : Numeric.Tree T W) (D : MatrixD V W) (w : W) (t : Finset V) : Prop where
  shape : B.Shape
  label : ∀ i, Label B (D i)
  loc : w ∈ B.verts
  anchor : ∀ i ∈ t, D i w = 0

end Dock

end
end FastLDMI.Gliding
