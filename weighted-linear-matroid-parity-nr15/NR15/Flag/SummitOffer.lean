import NR15.Flag.SummitExpense
import NR15.Flag.PublicGrow

/-! Correctness of the complete static algorithm, for any
calendared family whose current stars are all active. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Summit
open NR53 NR53.Phys NR53.Phys.Bands NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front NR53.Skew NR53.Skew.Hubs NR53.Packing Finset Matrix Module
open NR15.Root.Tags NR15.Tier.Tree NR15.Run NR15.Tier NR15.Root
open Numerical Course Sight
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N m : ℕ}
  {x : Cabinet F} {M : Fold.Panel F} {y : Publication F N (Fin m)}
  {K : Type} {τ : Reprice.Task K N} {f : (Fin m) → K}
  {A : Matrix (Fin N) (Fin N) F} {pay : Fin m → ℤ} (r : Profile M x τ f)
  {ξ : Fold.Slot x → BasisAt F N} {γ : Fold.Slot x → TagAt N} {ψ : BasisAt F N}
  {J : Relay.Solver F} (ok : NR15.Root.TF.Sound F J)
  {δ : ℝ} (pos : 0 < δ) {z : Course.State F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)} {Q : H → Tagged F (Fin N) (Fin m)}
  (stack : Stacked R x P)
  [Fintype U] [Fintype H] [DecidableEq H]
  (q : Calendar A τ f pay (Front.paint N x.1.1) R (evalAt N x.1.1.1.2) (piles N x) P Set.univ Q)
  (safe : Safe Q Set.univ)
  (eq : ∀ i, y 0 i = Q (R.ofAxis i))
  (done : Course.Finished r.sound M y (Front.paint N x.1.1) (Course.count N) z ξ γ ψ)
  {d : H → Ledger F N (Fin m)} {θ : ∀ l, (d l).Slot → Fin N}
  (g : ∀ l, Vault.Registered x y (Front.paint N x.1.1) M z ψ (R.hub l) (d l) (θ l))
local notation "v₁" => load M z N (Level.count x)
local notation "s₁" => Front.paint N (Prod.fst (Prod.fst x))


def Answer (R : Hubs D H) (x : Cabinet F) (Q : H → Tagged F (Fin N) (Fin m))
    (b : Slab F) :=
  ∃ d : H → Ledger F N (Fin m), ∃ a,
    Crown.Valid d R x Q ∧ Crown.Stored d R x a b.1 ∧ ∀ i, a i < b.2

include r ok pos stack q safe
theorem offered :
    ∃ b, Proves J δ (M,N,Level.count x,m) b (work δ N (Level.count x) m) ∧
      Answer R x Q b := by
  have light := paint_ok x N
  obtain ⟨y,e,c⟩ := q.publish safe (fun _ _ => Set.mem_univ _) (Slice.start stack)
  have j := q.growing (Slice.start stack) r.sound
  obtain ⟨z,ξ,γ,ψ,u,p⟩ := Course.solve light r ok c j pos
  choose d θ g using fun l => Vault.issued light r p stack q safe e l (Set.mem_univ _)
  have h := fits r pos stack q e p g
  have m₁ : Course.price δ N (Level.count x) m ≤ work δ N (Level.count x) m :=
    le_add_of_nonneg_right (zero_le_one.trans h.1)
  have m₂ : cost δ N (Level.count x) ≤ work δ N (Level.count x) m :=
    le_add_of_nonneg_left (zero_le_one.trans (Course.covers pos _ _ _).1)
  refine ⟨(output (load M z N (Level.count x)),N),⟨z,⟨m₁,u.2⟩,?_,rfl⟩,
    d,addr θ,ledger r stack e g,received r stack q e p g,fun i => (θ i.1 i.2).isLt⟩
  rcases h with ⟨a,⟨b,c₁,d₁,e₁⟩,f₁,g₁,h₁,j₁⟩
  exact ⟨a.trans m₂,⟨b.trans m₂,c₁.trans m₂,d₁,e₁.trans m₂⟩,
    f₁,g₁.trans m₂,h₁.trans m₂,j₁.trans m₂⟩

end NR15.Flag.Ordered.Bottom.Pass.Summit
