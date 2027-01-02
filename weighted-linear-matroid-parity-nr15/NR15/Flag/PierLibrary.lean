import NR15.Flag.PierIssue
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace NR15.Flag.Ordered.Bottom.Pass.Pier
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree NR53.Phys.Bands NR53.Packing
open NR15.Tier NR15.Run NR15.Tier.Fold
open NR15.Flag.Ordered NR15.Flag.Aux
open scoped Classical
open Sight Course Vault
variable {F : Type} [Field F] [DecidableEq F]
  {N m t : ℕ} {x : Cabinet F} {s : Fin N → ℤ} {i j : Fin N} {a : Fold.Slot x}
  {M : Fold.Panel F} {y : Publication F N (Fin m)} {d : Ledger F N (Fin m)}
  {K : Type} {τ : Reprice.Task K N} {f : Fin m → K} (r : Profile M x τ f)
  {E : (Fin N → F) →ₗ[F] (Fin N → F)} {Q : Mix.Reg F N} {ξ : Mem ℕ}
open Ridge Vessel
variable {e : Win.Scene F N m x} {v : Win.Sweep.Output F} (D : Win.Ledger e v)

theorem root_top (p : Level.Sound N x) (h : top a = 0) : Ridge.root p a := by
  rintro ⟨b,l⟩
  exact Nat.succ_ne_zero _ (l.1.1.symm.trans h)

include D
theorem physical (i j : Fin N) (m : j ∈ Level.cell x 0 i) :
    ∃ X, Local x e.s 0 (Level.cell x 0 i) j X ∧
      D.data.physical e.duration j = e.E 0 X := by
  rw [D.data.rows]
  by_cases h₀ : Vault.Wide x i
  · obtain ⟨a,b,h⟩ := Vault.root h₀ e.p
    subst i
    have t := root_top e.p h
    have z := D.published a t
    have w : j ∈ Level.cell x (top a) (hub e.p a) := h.symm ▸ m
    have u : j ∈ Body e.p a := in_body.mpr w
    have y : ∀ z, Flock.reached e.p z e.duration → j ∈ Body e.p z →
        Flock.ticket e.p z ≤ Flock.ticket e.p a := by
      intro r g k
      by_contra! l
      have o := Flock.order t g.1 u k l
      exact o.not_ge (within_rank (Torch.Above.at_axis u k (h.trans_le (Nat.zero_le _))).2)
    rw [Flock.settled_top (e.reached a t) u y,z.entire]
    refine ⟨(D.book a t).out.physical j,h ▸ z.ledger.physical j w,?_⟩
    exact ((D.book a t).on_row j).symm.trans (by rw [h])
  rw [Flock.settled_empty (fun _ _ => Vault.unvisited m h₀ _)]
  exact ⟨axis F j,Local.axis m,(e.env.walk.fixed e.p e.env.broad m h₀).symm⟩

theorem library : Library e.p e.V e.s e.a (v.1.1,v.1.2.1)
    (e.E 0) (D.data.lot e.duration) e.ξ := by
  refine ⟨D.leaves,?_,?_⟩
  · intro a h
    have g := root_top e.p h
    have w := D.published a g
    obtain ⟨θ,b⟩ := w.ledger.card
    refine ⟨_,θ,e.stop a,(D.book a g).out.value,b,w.ledger.under,?_⟩
    intro j c u
    refine Or.inl (Or.inr ⟨a,g,trivial,?_⟩)
    rw [D.data.arms,w.arms]
    change (D.book a g).arms c (Bundle.name (v.1.1 a.val).1 j.val) _ 
    rw [w.card,← h]
    exact (D.book a g).delivered j c u
  intro i j m
  obtain ⟨X,u,h⟩ := physical D i j m
  exact ⟨X,u,fun c t => Or.inr ⟨j,mem_univ _,rfl,t,h⟩⟩

end NR15.Flag.Ordered.Bottom.Pass.Pier
