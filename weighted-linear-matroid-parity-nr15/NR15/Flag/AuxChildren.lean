import NR15.Flag.AuxOutput
import NR15.Flag.PublicCells

/-! A retained occurrence induces a canonical bijection of its
children, even when their global names have changed. -/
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

abbrev ChildrenAt (z : Layer R p s h P) (k : H) :=
  ↥(NR15.Flag.Ordered.TF.Children z k)

def childAt (z : Layer R p s h P) (k : H) (l : ChildrenAt z k) := z.hubs.hub l.val

structure Follows (x : Cabinet F) (a : Node N) (z : Layer R p s h P)
    (k : H) : Prop extends Boundary x a z k where
  next : ∀ i ∈ region x a, Level.label x i.val (a.2+1) = (z.hubs.hub (z.hubs.ofAxis i)).val
  below : ∀ i ∈ region x a, a.2 + 1 ≤ Level.depth x i.val

theorem follows (u : Release x A τ f pay Y g T z q)
    (l : g < Level.depth x (R.hub k).val)
    (own : Level.Own x N) (sums : ∀ i : Fin N, Pile.Sums i.val (x.2 i.val)) :
    Follows x (R.hub k,g) z k := by
  have t := boundary u l own sums
  exact ⟨t,fun i m => u.outer.pin i (u.below l i ((t.space _).mp m)),
    fun i m => u.below l i ((t.space _).mp m)⟩

namespace Follows
variable (v : Follows x a z k)
include v

theorem base (l : ChildrenAt z k) : childAt z k l ∈ region x a := by
  rw [v.space,← z.belongs,childAt,z.hubs.own]
  exact l.prop

def branch (v : Follows x a z k) (i : Fin N) (p : i ∈ region x a) : ChildrenAt z k :=
  ⟨z.hubs.ofAxis i,(z.belongs _).trans ((v.space _).mp p)⟩

theorem at_head (l : ChildrenAt z k) :
    v.branch _ (v.base l) = l := Subtype.ext (z.hubs.own _)

theorem branch_eq {i j : Fin N} {u : i ∈ region x a} {w : j ∈ region x a} :
    v.branch i u = v.branch j w ↔
      Level.label x i.val (a.2+1) = Level.label x j.val (a.2+1) := by
  rw [v.next _ u,v.next _ w,Fin.val_inj]
  constructor
  · exact fun h => congrArg z.hubs.hub (congrArg Subtype.val h)
  intro e
  exact Subtype.ext ((z.hubs.own _).symm.trans ((congrArg z.hubs.ofAxis e).trans (z.hubs.own _)))

end Follows
end NR15.Flag.Aux
