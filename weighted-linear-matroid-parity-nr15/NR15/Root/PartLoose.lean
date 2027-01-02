import NR15.Root.PartFlow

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
    (pr : Graded K p Neg.neg) (idx : n < b.1) (v₀ : Slice K h χ e T S (b.2 n))
    (q₀ : pending e T q) (prev : Listed K h e χ p (Fintype.card I / 2) univ L T A)

local notation "X" => atBlock v b n q A
local notation "chunk" => Prod.snd (Prod.snd b n)
local notation "darkIds" => picked v (source v)
local notation "fees" => credit χ S

include idx in
theorem forward (q : Mem Bool) (A : Inventory F) (v : Seed F) :
    (engine F).done (atBlock v b n q A) = false :=
  decide_eq_false (Nat.not_le_of_lt idx)

include s a g pr idx v₀ q₀ prev
theorem via_direct (m : (b.2 n).1 ≠ 1) (P : ℕ) : transfer P K h e χ p v b n A q T S := by
  have y : ∀ i ∈ S, FreeAt K h χ T i := by
    intro i u
    rcases v₀.taken with ⟨_,d⟩|⟨r,_⟩|⟨_,d,e⟩
    · exact (d i (v₀.side u)).mp u
    · exact (m r).elim
    exact .inl fun j z => a.inside _ _ ((e j z _ (v₀.side u)).trans (a.idem _).symm)
  have p₁ := pick_ok s (S:=univ) s.all
  have h₁ := bucket s.all s.inj s.index
  obtain ⟨M,z⟩ := written s v₀.listed p₁ q₀ g pr a v₀.full v₀.side y h₁ (sz/2)
  have d := z.length
  have e := card_sdiff_of_subset v₀.side
  have v₁ := card_le_card v₀.side
  obtain ⟨l,c⟩ := stage_charge s v₀.listed p₁ v₀.ne
  let r := writeLoose v chunk darkIds q (patches X)
  have w : r.1+1 ≤ fees := by have t := credit_left (χ:=χ) v₀.ne; dsimp [r,patches,atBlock,header]; omega
  have j := direct_run (x:=X) (A:=r) (loose_job_run (v:=v) (q:=q) (keys:=patches X) l c) c w
  refine ⟨_,_,prev.concat z,?_⟩
  intro C k u
  have r₁ : (engine F).recurse X = false := decide_eq_false m
  exact (Nest.Work.next (forward idx q A v) r₁ j u).inc (by unfold grant; omega)

end NR15.Root.Partition
