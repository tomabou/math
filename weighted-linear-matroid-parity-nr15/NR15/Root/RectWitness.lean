import NR15.Root.NestWork
import NR15.Root.SelectionPass
import NR15.Root.Process
import NR15.Root.CastParts

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Partition
open NR53 NR15.Run Finset NR15.Root.Flag NR15.Root.Flag.M1
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module

variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {K : Matrix I I F} {h : I → I} {e : I → ℕ} {χ : I → Bool} {p : I → ℤ}
    {S T U V B : Finset I} {v : Seed F} {f : I → F} {l t u : Stack} {L M : List (Section I F)}
    {i j k : I} {m n a b : ℕ} {A C : Inventory F} {q : Mem Bool} {D : Mem F}

abbrev Trial (F : Type) := (Grid F × Mem Bool) × Stack × Stack
abbrev Notice := Bool × ℕ
abbrev Wins := Notice × Mem Notice
def mute : Notice := (false,0)
def none : Wins := (mute,fun _ => mute)
def num (x : Trial F) := x.2.1.1*x.2.2.1
def col (x : Trial F) (i : ℕ) := x.2.1.2 (i/x.2.2.1)
def line (x : Trial F) (i : ℕ) := x.2.2.2 (i%x.2.2.1)
def wins (x : Trial F) (i : ℕ) :=
  x.1.2 (line x i) && decide (x.1.1 (col x i) (line x i) ≠ 0)
def action (x : Trial F) (j : ℕ) (s : Wins) : Wins :=
  if wins x j then ((true,line x j),store s.2 (col x j) (true,line x j)) else s

def running (x : Trial F) := scan none (action x)
def detect (x : Trial F) := running x (num x)

theorem quick_detect : Quick F num (detect (F:=F)) :=
  payScan (by circuit) (by circuit)
    (show Fixed F (fun x : (Trial F × ℕ) × Wins => action x.1.1 x.1.2 x.2) by circuit)
    (Quick.unit _) (fun _ => by simp)

variable {x : Trial F}
def win (x : Trial F) (k : ℕ) (test : ℕ → Prop) (y : Notice) :=
  (y.1 = true → ∃ i < k, wins x i = true ∧ test (col x i) ∧ y.2 = line x i) ∧
  (∀ i < k, wins x i = true → test (col x i) → y.1 = true)

theorem running_win (x : Trial F) (k : ℕ) :
    win x k (fun _ => True) (running x k).1 ∧
    ∀ j, win x k (fun t => j = t) ((running x k).2 j) := by
  induction k with
  | zero => simp [win,running,scan,none,mute]
  | succ k ih =>
    change win _ _ _ (action x k (running x k)).1 ∧
      ∀ j, win _ _ _ ((action x k (running x k)).2 j)
    unfold action
    split
    next e =>
      refine ⟨⟨fun _ => ⟨k,by omega,e,trivial,rfl⟩,fun _ _ _ _ => rfl⟩,?_⟩
      intro j
      dsimp only
      by_cases d : j = col x k
      · rw [d,store_same]
        exact ⟨fun _ => ⟨k,by omega,e,rfl,rfl⟩,fun _ _ _ _ => rfl⟩
      rw [store_other _ _ d]
      refine ⟨fun a => ?_,fun i u b c => (ih.2 j).2 i (by grind) b c⟩
      obtain ⟨i,r,t⟩ := (ih.2 j).1 a
      exact ⟨i,by omega,t⟩
    next e =>
      constructor
      · refine ⟨fun a => ?_,fun i u b c => ih.1.2 i (by grind) b c⟩
        obtain ⟨i,r,t⟩ := ih.1.1 a
        exact ⟨i,by omega,t⟩
      intro j
      refine ⟨fun a => ?_,fun i u b c => (ih.2 j).2 i (by grind) b c⟩
      obtain ⟨i,r,t⟩ := (ih.2 j).1 a
      exact ⟨i,by omega,t⟩

end NR15.Root.Partition
