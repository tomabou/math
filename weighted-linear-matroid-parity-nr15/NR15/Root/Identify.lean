import NR15.Root.ConcatTape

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

variable (s : Stored K h e χ v)
    (l₀ : Stack.Lists l (S.image e)) (t₀ : Stack.Lists t ((dark χ univ).image e))
    (q₀ : pending e T q) (g : Graded K χ Bool.not) (pr : Graded K p Neg.neg)

abbrev FindArg (F : Type) := ((Seed F × Stack) × Stack) × Mem Bool

def identify (F : Type) [Field F] [DecidableEq F] : Job F (FindArg F) ℕ :=
  ((Job.fast _ _ quick_detect).along
    (fun x => tryRows x.1.1.1 x.2 x.1.1.2 x.1.2) (by circuit)).seq <|
  ((Job.fast _ _ quick_extract).along (fun x => (x.1.1.1.2,shade x.1.1.1.1)) (by circuit)).seq <|
  ((Job.fast _ _ quick_detect).along (fun x =>
    tryRows x.1.1.1.1.1 x.1.1.2 x.2 (source x.1.1.1.1.1)) (by circuit)).seq <|
  ((Job.fast _ _ quick_extract).along
    (fun x => (source x.1.1.1.1.1.1,x.1.1.1.2)) (by circuit)).seq <|
  Job.step (fun x => firstName x.1.1.1.2 x.1.2 x.2) (by circuit)

theorem identify_run (x : l.1 * t.1 + 1 ≤ n)
    (y : (picked v l).1*(source v).1+1 ≤ n) (z : l.1+1 ≤ n)
    (w : (source v).1+1 ≤ n) :
    (identify F).Runs (((v,l),t),q) (survivor v l t q) n := by
  let x₁ := ((((v,l),t),q),detect (tryRows v q l t))
  let x₂ := (x₁,picked v l)
  let x₃ := (x₂,detect (tryRows v q x₂.2 (source v)))
  let x₄ := (x₃,extract (source v) q)
  exact ⟨x₁,⟨rfl,rfl,x⟩,x₂,⟨rfl,rfl,z⟩,x₃,⟨rfl,rfl,y⟩,x₄,⟨rfl,rfl,w⟩,⟨rfl,by omega⟩⟩

end NR15.Root.Partition
