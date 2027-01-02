import NR15.Root.ClipMark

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

variable (s : Stored K h e χ v)
    (l₀ : Stack.Lists l (S.image e)) (t₀ : Stack.Lists t ((dark χ univ).image e))
    (q₀ : pending e T q) (g : Graded K χ Bool.not) (pr : Graded K p Neg.neg)

def firstName (x y : Wins) (u : Stack) :=
  if x.1.1 then x.1.2 else if y.1.1 then y.1.2 else u.2 0
def survivor (v : Seed F) (l t : Stack) (q : Mem Bool) :=
  firstName (detect (tryRows v q l t))
    (detect (tryRows v q (picked v l) (source v))) (extract (source v) q)

theorem ray_nonzero (y : Path.RankOne K S T)
    (m : j ∈ T) (u : ∃ i ∈ S, K j i ≠ 0) : RowOf S T K j := by
  obtain ⟨i,b,c⟩ := u
  obtain ⟨d,a,p⟩ := y
  rw [p _ b _ m] at c
  refine ⟨m,?_⟩
  intro k r i e z
  rw [p _ e _ m] at z
  rw [p _ e _ r,(mul_eq_zero.mp z).resolve_left (mul_ne_zero_iff.mp c).1,mul_zero]

include s l₀ t₀ q₀ g
theorem survived (n : T.Nonempty) (r : Path.RankOne K S T) :
    ∃ j, RowOf S T K j ∧ survivor v l t q = e j := by
  have t₁ := pick_ok s l₀
  unfold survivor firstName
  split
  next a =>
    obtain ⟨j,b,c,d⟩ := chosen_line s l₀ t₀ q₀ a
    exact ⟨j,ray_nonzero r b d,c⟩
  next a =>
    split
    next b =>
      obtain ⟨j,u,c,d⟩ := chosen_line s t₁ (B:=univ) s.all q₀ b
      obtain ⟨i,m,t⟩ := d
      exact ⟨j,ray_nonzero r u ⟨i,(mem_filter.mp m).1,t⟩,c⟩
    next b =>
      obtain ⟨j,y,d⟩ := select_first s q₀ n
      refine ⟨j,⟨y,?_⟩,d⟩
      intro k o i u _
      by_contra h
      have t := g k i h
      by_cases m : χ k = true
      · exact a (fires s l₀ t₀ q₀ u (mem_filter.mpr ⟨mem_univ _,m⟩) o h).1
      have e : χ i = true := by simp [t,Bool.eq_false_iff.mpr m]
      exact b (fires s t₁ (B:=univ) s.all q₀ (mem_filter.mpr ⟨u,e⟩) (mem_univ _) o h).1

end NR15.Root.Partition
