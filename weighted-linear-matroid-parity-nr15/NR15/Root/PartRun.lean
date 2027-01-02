import NR15.Root.PartReduce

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

variable {P : ℕ} {x w z : Cursor F} {b B₀ : Blocks} {d r : ℕ}
local notation "sz" => Fintype.card I

def solve (F : Type) [Field F] [DecidableEq F] : Job F (Seed F) (Inventory F) :=
  ((initial F).along id (by circuit)).seq <|
    (Job.step (fun x => (x.2,limit (source x.1).1)) (by
      simp only [limit,pow_succ,pow_zero]
      circuit)).seq (engine F).execute

def wage (n r : ℕ) := scale n r n (level n)+1

theorem produced (s : Stored K h e χ v) (a : Stars K h) (g : Graded K χ Bool.not)
    (pr : Graded K p Neg.neg) :
    ∃ A L, (solve F).Runs v A (wage sz (R χ)) ∧
      Listed K h e χ p (sz / 2) univ L ∅ A := by
  obtain ⟨x,A,L,n,m,y,z,t,w⟩ := solves s a g pr le_rfl
  have b : m ≤ limit (source v).1 := by
    rw [s.len]
    exact le_trans (by omega) (w.trans safe)
  refine ⟨_,_,⟨(v,x),⟨rfl,(initial F).mono y ?_⟩,
    (x,limit (source v).1),⟨rfl,Nat.succ_pos _⟩,(engine F).execute.mono (z.run b) ?_⟩,t⟩
  all_goals unfold wage; omega

end NR15.Root.Partition
