import NR15.Flag.AuxChildren

/-! Equivariance of the child selectors. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree NR15.Flag.Ordered
open NR15.Root NR53.Phys.Bands
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i j : Fin N}
  {K : Type} {τ : Reprice.Task K N}
  {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
  {Y : Publication F N L}
  {x : Cabinet F} {g : ℕ} {a : Node N}

variable {M : ℕ} {σ : Fin N → Fin M}
  {p' s' : Fin M → ℤ} {h' : Fin M → Pile F}
  {U' H' : Type} {D' : Skew.Family F (Fin M) U'} {R' : Hubs D' H'}
  {P' : H' → FamilyOut F (Fin M)}
  {L' : Type} [DecidableEq L']
  {z' : Layer R' p' s' h' P'} {q' : z'.Tops → Tagged F (Fin M) L'}
  {k' : H'} {T' : Set H'} {i' j' : Fin M}
  {K' : Type} {τ' : Reprice.Task K' M}
  {A' : Matrix (Fin M) (Fin M) F} {f' : L' → K'} {pay' : L' → ℤ}
  {Y' : Publication F M L'}
  {y : Cabinet F} {g' : ℕ} {b : Node M}

namespace Corresponds
variable (c : Corresponds x y σ a b) (v : Follows x a z k) (w : Follows y b z' k')
    (inj : Set.InjOn σ (region x a))

include c v w
def attach (c : Corresponds x y σ a b) (v : Follows x a z k) (w : Follows y b z' k')
    (l : ChildrenAt z k) : ChildrenAt z' k' := w.branch _ (c.enter (v.base l))

theorem pick (m : i ∈ region x a) :
    c.attach v w (v.branch i m) = w.branch _ (c.enter m) := by
  apply w.branch_eq.mpr
  rw [c.children _ (v.base _) _ (v.next _ (v.base _)),c.children _ m _ (v.next _ m)]
  unfold childAt
  rw [z.hubs.own]
  rfl

theorem preserved (l : ChildrenAt z k) :
    childAt z' k' (c.attach v w l) = σ (childAt z k l) := by
  have t : Level.label x (childAt z k l).val (a.2+1) = (childAt z k l).val := by
    rw [v.next _ (v.base _),childAt,z.hubs.own]
  have h := c.children _ (v.base _) _ t
  rw [w.next _ (c.enter (v.base _)),Fin.val_inj] at h
  exact h

include inj
theorem injective : Function.Injective (c.attach v w) := by
  intro l r u
  have h := congrArg (childAt z' k') u
  rw [c.preserved v w,c.preserved v w] at h
  have e := congrArg z.hubs.ofAxis (inj (v.base _) (v.base _) h)
  rw [childAt,childAt,z.hubs.own,z.hubs.own] at e
  exact Subtype.ext e

omit inj in
theorem surjective : Function.Surjective (c.attach v w) := by
  intro l
  have t := w.base l
  rw [← c.space] at t
  obtain ⟨j,u,e⟩ := mem_image.mp t
  refine ⟨v.branch j u,?_⟩
  rw [c.pick v w]
  apply Subtype.ext
  change z'.hubs.ofAxis (σ j) = _
  rw [e,childAt,z'.hubs.own]

def align (c : Corresponds x y σ a b) (v : Follows x a z k) (w : Follows y b z' k')
    (inj : Set.InjOn σ (region x a)) : ChildrenAt z k ≃ ChildrenAt z' k' :=
  Equiv.ofBijective (c.attach v w) ⟨c.injective v w inj,c.surjective v w⟩

end Corresponds
end NR15.Flag.Aux
