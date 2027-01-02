import NR15.Root.PartJobs

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Partition
open NR53 NR15.Run Finset NR15.Root.Flag NR15.Root.Flag.M1
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {K : Matrix I I F} {h : I → I} {e : I → ℕ} {χ : I → Bool} {p : I → ℤ}
    {S T U V B : Finset I} {v : Seed F} {f : I → F} {l t u : Stack} {L M : List (Section I F)}
    {i j k : I} {m n : ℕ} {A C : Inventory F} {q : Mem Bool} {D : Mem F}

variable {x w z : Cursor F} {b : Blocks} {r u' d f' : ℕ}
local notation "step" => engine F
def startCost (i j : ℕ) := DNS.ticks i * (workload i j + 1)
theorem init_ready (s : Stored K h e χ v) (g : Graded K χ Bool.not) (a : Stars K h) :
    ∃ b, Made K h e χ ∅ b ∧ (initial F).Runs v (start v b) (startCost (N I) (R χ)) := by
  obtain ⟨b,t,q⟩ := (ws (F:=F)).2 s a (fun i j d => by
    by_contra u
    have p := g i j u
    rw [d] at p
    cases e : χ j <;> simp [e] at p)
  have h : N I ≤ startCost (N I) (R χ) := by
    apply le_trans _ (Nat.le_mul_of_pos_left _ (show 0 < DNS.ticks _ from Nat.succ_pos _))
    apply le_trans _ (Nat.le_succ _)
    exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (Nat.succ_pos _)))
  have l : (source v).1+1 ≤ startCost (N I) (R χ) := by rw [s.len]; exact h
  let y := ((v,b),picked v (source v))
  let H := (y,buckets (source v) (up v) (source v).1)
  exact ⟨b,q,(v,b),⟨rfl,_,t,le_rfl,by omega⟩,y,⟨rfl,rfl,l⟩,H,⟨rfl,rfl,l⟩,⟨rfl,by omega⟩⟩

theorem direct_run
    (v : (loose_job F).Runs (((onset x,group x),painted x),active x,patches x) A n)
    (l : (group x).1+1 ≤ n) (c : A.1+1 ≤ n) :
    (engine F).direct.Runs x (next x (remove (group x) (active x)) (concat (transcript x) A)) n :=
  ⟨(x,A),⟨rfl,v⟩,((x,A),concat (transcript x) A),⟨rfl,rfl,c⟩,
    (((x,A),concat (transcript x) A),remove (group x) (active x)),⟨rfl,rfl,l⟩,⟨rfl,by omega⟩⟩

theorem fork_run {y : M1.Report F}
    (l : (group x).1+1 ≤ n) (c : y.1.1+1 ≤ n)
    (t : (identify F).Runs (((onset x,group x),painted x),remove (group x) (active x)) m n)
    (w : (m1op F).Runs ((onset x,group x),m) y n)
    (u : (initial F).Runs (slide (onset x) y.2) z n) :
    (engine F).fork.Runs x (next x (remove (group x) (active x)) (concat (transcript x) y.1),z) n := by
  let x₁ := (x,remove (group x) (active x))
  let x₂ := (x₁,m)
  let x₃ := (x₂,y)
  let x₄ := (x₃,concat (transcript x) y.1)
  exact ⟨x₁,⟨rfl,rfl,l⟩,x₂,⟨rfl,t⟩,x₃,⟨rfl,w⟩,x₄,⟨rfl,rfl,c⟩,(x₄,z),⟨rfl,u⟩,⟨rfl,by omega⟩⟩

theorem pop_run (x : Cursor F) (c : A.1+1 ≤ n) :
    (engine F).pop.Runs (x,A) (more x (concat (transcript x) A)) n :=
  ⟨((x,A),concat (transcript x) A),⟨rfl,rfl,c⟩,⟨rfl,by omega⟩⟩

end NR15.Root.Partition
