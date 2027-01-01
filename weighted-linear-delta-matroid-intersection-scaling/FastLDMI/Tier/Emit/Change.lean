import FastLDMI.Tier.Emit.Region

/-! # Restriction of an expanded packet to its active coordinates -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Emit
open Polar Arbor Polar.Frontier Batch
noncomputable section

variable {U V K : Type} [Field K] [DecidableEq U] [DecidableEq V]
    {C : V → Prop} {e : U → V} {F : Packet V K} {B : Packet U K} {q : V → ℤ}
    {i j : V}

omit [DecidableEq U] in
theorem border_turn (K : Type) [Field K] (C : V → Prop) (D : Finset V) :
    Borderless (C ∘ slot) (turn K D) := by
  intro i j p
  have u : changeAt D i = j := by
    by_contra t
    exact p (one_apply_ne t)
  subst j
  rcases i with i|i <;> by_cases r : i ∈ D <;> simp [changeAt,r,slot]

theorem block_turn (K : Type) [Field K] (s : Span C e) (i : U) :
    block e (turn K {e i}) = turn K {i} := by
  ext j k
  have p : changeAt {e i} (Tier.both e j) = Tier.both e (changeAt {i} j) := by
    rcases j with j|j <;> by_cases z : j = i <;>
      simp [changeAt,Tier.both,s.inj.eq_iff,z]
  simp only [block,turn,submatrix_apply,id_eq,one_apply,p,(both_span s).inj.eq_iff]

namespace Region
variable (a : Region C e F B)
include a

omit [DecidableEq U] in
theorem border_skew : Borderless C F.skew := by
  intro i j n
  have u : C i ∧ C j := by by_contra t; exact n (a.zero _ _ t)
  exact iff_of_true u.1 u.2

omit [DecidableEq U] in
theorem border_slide : Borderless (C ∘ slot) (slide F.skew) := by
  have p : LocalTo C F.skew := fun _ _ n => propext (a.border_skew n)
  exact fun _ _ n => Iff.of_eq (Local.slide p n)

variable [Fintype U] [Fintype V]

theorem change (u : IsUnit F.linear.det) : block e F.change = B.change := by
  rw [Packet.change,block_right (border_turn _ _ _) a.span,
    block_left (border_turn _ _ _) a.span,block_left a.border_slide a.span,
    block_slide a.span,block_basis a.border a.span u,a.linear,a.skew,← a.hub,← a.initial,
    block_turn _ a.span,block_turn _ a.span]
  rfl

omit [Fintype U] [DecidableEq U] in
theorem border_change : Borderless (C ∘ slot) F.change := by
  have p : LocalTo C F.linear := fun _ _ n => propext (a.border n)
  have b : Borderless (C ∘ slot) (Polar.basis F.linear) := fun _ _ n => Iff.of_eq (Local.basis p n)
  exact ((border_turn _ _ _).mul (a.border_slide.mul b)).mul (border_turn _ _ _)

end Region
end
end FastLDMI.Tier.Emit
