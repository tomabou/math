import NR15.Root.PartFork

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

variable (s : Stored K h e χ v) (a : Stars K h) (g : Graded K χ Bool.not)
   (pr : Graded K p Neg.neg) (ch : Children P a e χ p v)

def Front (b c : Blocks) :=
  b.1 ≤ c.1 ∧ ∀ i < b.1, c.2 i = b.2 i

local notation "funds" => grant P χ (level (Fintype.card I))
include s a g pr ch
theorem collect (x : Made K h e χ T b) (r : Front b B₀) :
    ∃ A L q n, Listed K h e χ p (sz/2) univ L T A ∧ pending e T q ∧
      Back (start v B₀) (atBlock v B₀ b.1 q A) n ∧ n + funds T = funds univ := by
  induction x with
  | start =>
    refine ⟨empty F,[],fun _ => true,0,
      ⟨.nil _,⟨rfl,by simp⟩,by simp [Toned],by simp [Strict]⟩,
      fun _ => by simp,Back.refl _,by simp⟩
  | @next T S b u h₀ w ih =>
    have y : b.1 < B₀.1 := r.1
    have t : Front b B₀ := by
      refine ⟨y.le,?_⟩
      intro i l
      rw [r.2 i (Nat.lt_succ_of_lt l)]
      exact store_other _ _ l.ne
    obtain ⟨A,L,q,n,l,p₀,c,d⟩ := ih t
    have z : B₀.2 b.1 = u := by
      rw [r.2 b.1 (Nat.lt_succ_self _)]
      exact store_same ..
    have f : Slice K h χ e T S (B₀.2 b.1) := z.symm ▸ w
    have m : transfer P K h e χ p v B₀ b.1 A q T S := by
      by_cases o : (B₀.2 b.1).1 = 1
      · exact via_fork s a g pr y f p₀ l o ch
      exact via_direct s a g pr y f p₀ l o _
    obtain ⟨M,C,e,u⟩ := m
    refine ⟨_,_,_,_,e,mask_removed s f.listed p₀,c.extend u,?_⟩
    rw [Nat.add_assoc,← grant_split _ _ _ f.side]
    exact d

theorem completed (lim : sz ≤ P) : Solves P K h e χ p v := by
  obtain ⟨b,u,t⟩ := init_ready s g a
  obtain ⟨A,L,q,n,y,_,z,d⟩ := collect s a g pr ch u ⟨le_rfl,fun _ _ => rfl⟩
  have x : (engine F).done (atBlock v b b.1 q A) = true := decide_eq_true le_rfl
  have w := z A 1 (.halt x ⟨rfl,Nat.zero_lt_one⟩)
  refine ⟨_,_,_,_,_,t,w,y,le_trans ?_ (grant_full lim χ (level sz))⟩
  omega

end NR15.Root.Partition
