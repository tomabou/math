import NR15.Flag.PassArchive

/-! Stability of both the entrance data and the past solved
slots under a later extension of the common archive. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {m : ℕ}
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) (Fin m)}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : (Fin m) → K} {pay : (Fin m) → ℤ}
    {Q : H → Tagged F (Fin N) (Fin m)}


open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} {j : Fin N}



open NR53.Packing NR15.Tier NR15.Run
variable [DecidableEq F] {M : Fold.Panel F} {y : Publication F N (Fin m)}
    {d : Ledger F N (Fin m)} (r : Profile M x τ f)



variable {a : Fold.Slot x} {b₀ : Level.Sound N x}
open NR15.Tier

variable {Z Z' : TagTree.Array} {n n' v v' : ℕ} {u : Card} {θ : d.Slot → Fin N}
    (light : Paint x s)
    (leaves : Identifies M Z m)
    (room : max N m ≤ n)

namespace Bottom

open NR15.Tier.Fold
namespace Pass
variable {L ℓ t₀ j₀ k₀ : ℕ} {e : Fin L ≃ Fold.Bucket b₀ ℓ}
    {i₀ j₁ : Fin L}
    {ξ ξ' : Fold.Slot x → BasisAt F N} {γ γ' : Fold.Slot x → TagAt N}
    {ψ : BasisAt F N} {P₀ : Bundle.Packet} {o₁ : Outlet F} {W : Mem Card}

variable {G G' : Archive F}
    (z₀ : Schedule b₀ M ℓ e)
    (run : Running b₀ M e y s n G ξ γ ψ t)
    (ext : Extends e t G ξ γ G' ξ' γ')



theorem earlier (u : Child b₀ (e i₀).val a) (v : ¬Heavy b₀ (e i₀).val a) :
    lev b₀ a < ℓ := by
  have p : lev b₀ a ≤ lev b₀ (e i₀).val := Nat.log_mono_right (card_le_card u.sub)
  exact (lt_of_le_of_ne p (fun t => v ⟨u,t.symm⟩)).trans_eq (e i₀).property

include ext run
theorem still_front (i : Fin L) : Frontier b₀ (e i).val ξ' ψ := by
  refine ⟨?_,(run.front i).tiny⟩
  intro a p h j l
  rw [← (ext.prior _ (Or.inl (earlier p h))).2.1]
  exact (run.front i).below a p h j l

theorem still_printed (h : entered e t a) (v : t ≤ t₀)
    (m : TagTree.Agrees G.1.2 G'.1.2 (address N n t)) :
    Printed x y s (top a) (hub b₀ a) (G'.1.1 a.val) G'.1.2 (address N n t₀)
      (limit b₀ a) (ξ' a) (γ' a) := by
  obtain ⟨f,r,w⟩ := ext.prior a h
  rw [← f,← r,← w]
  exact (run.ready a h).grow m (address_mono v) le_rfl

include z₀ in
theorem still_past (p : i₀.val < t) :
    logged b₀ (e i₀).val y s (address N n i₀.val) G'.1.1 ξ' γ' ψ (G'.2 i₀.val) := by
  obtain ⟨w,d,P,θ,Z,b,t₁⟩ := run.past _ p
  obtain ⟨f,r,v⟩ := ext.prior (e i₀).val (Or.inr ⟨i₀,p,rfl⟩)
  rw [← ext.scripts _ p]
  refine ⟨f.symm.trans w,d,P,θ,Z,persist (fun _ h => ext.prior _
    (entered_mono (earlier_child z₀ h.1) p.le)) b,?_⟩
  rw [← r,← v]
  exact t₁

end Pass
end Bottom
end NR15.Flag.Ordered
