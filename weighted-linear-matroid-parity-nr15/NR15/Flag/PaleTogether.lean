import NR15.Flag.PaleTwins
import NR15.Flag.PaleRefit
import NR15.Flag.RibbonRoll
import NR15.Flag.SlotWhole
import NR15.Flag.WarmServed
import NR15.Flag.WarmRevisit
import NR15.Flag.HarborFire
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
  {m : ℕ}
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) (Fin m)}
  {k : H} {T : Set H} {i j : Fin N}
  {K : Type} {τ : Reprice.Task K N}
  {A : Matrix (Fin N) (Fin N) F} {f : (Fin m) → K} {pay : (Fin m) → ℤ}
  {Y : Publication F N (Fin m)}
  {x : Cabinet F} {g : ℕ}

variable {M : ℕ} {σ : Fin N → Fin M}
  {p' s' : Fin M → ℤ} {h' : Fin M → Pile F}
  {U' H' : Type} {D' : Skew.Family F (Fin M) U'} {R' : Hubs D' H'}
  {P' : H' → FamilyOut F (Fin M)}
  {m' : ℕ}
  {z' : Layer R' p' s' h' P'} {q' : z'.Tops → Tagged F (Fin M) (Fin m')}
  {k' : H'} {T' : Set H'} {i' j' : Fin M}
  {K' : Type} {τ' : Reprice.Task K' M}
  {A' : Matrix (Fin M) (Fin M) F} {f' : (Fin m') → K'} {pay' : (Fin m') → ℤ}
  {Y' : Publication F M (Fin m')}
  {y : Cabinet F} {g' : ℕ}

open NR15.Flag.Ordered.TF
variable [DecidableEq F]
    {d : ↥(NR15.Flag.Ordered.TF.Children z k) → Ledger F N (Fin m)}
    {d' : ↥(NR15.Flag.Ordered.TF.Children z' k') → Ledger F M (Fin m')}
    {e : Cells d ≃ Cells d'}



variable [Fintype U] [Fintype U']



open NR15.Tier NR53.Packing Ordered.Pale
variable {P₀ P₁ : Fold.Panel F} {code code' : Epoch.Codes}
    {e₀ : Ledger F N (Fin m)} {e₁ : Ledger F M (Fin m')}
    {w : Log} {hit : Set (Fin N)}
    (r : Scene x A τ f pay Y g T z q k d)
    (r' : Scene y A' τ' f' pay' Y' g' T' z' q' k' d')
    {I : ChildrenAt z k ≃ ChildrenAt z' k'}
    {u : ChildrenAt z k} {u' : ChildrenAt z' k'}
    {π : ChildrenAt z k → ℕ} {n : ℕ}
    (v : Relation z k z' k' σ I)
    (l : Ivory.Sane d u π n)
    (legs : Legs x w σ P₀ P₁ code code')
    (inside : ∀ i ∈ region x (R.hub k,g), Aux.survives x w i)
    (old : ∀ i, i ≠ u → Dyad P₀ x s (g+1) (childAt z k i) (d i))
    (new : ∀ i, i ≠ u' → Dyad P₁ y s' (g'+1) (childAt z' k' i) (d' i))
    (pin : z'.hubs.hub u'.val = R'.hub k')

include r r' v l legs inside old new pin
theorem Ivory.together
    (same : Cloned σ (d u) (d' u'))
    (labels : Agreed Fin.val Fin.val (d u) (d' u'))
    (a : Agenda d u π n)
    (sized : (d u).n ≤ n)
    (ord : ∀ j, (a.main j).val = n - (d u).n + j.val) :
    ∃ e₁, Addition P₁ y A' τ' f' pay' s' Y' g' (R'.hub k') (d' u') e₁ ∧
      AtCell y Y' s' g' (R'.hub k') e₁ ∧
      Cloned σ a.result e₁ ∧ Agreed Fin.val Fin.val a.result e₁ := by
  have eq : u' = I u := Bottom.unique
    (pin.trans (v.pair.pin.trans ((congrArg σ l.main.symm).trans (v.heads _).symm)))
  subst u'
  have parts (i : ChildrenAt z k) :
      Cloned σ (d i) (d' (I i)) ∧ Agreed Fin.val Fin.val (d i) (d' (I i)) := by
    by_cases t : i = u
    · subst i;exact ⟨same,labels⟩
    have here := (r.ledger i).resident
    apply twin_dyad legs (old i t) (new _ (I.injective.ne t)) (v.heads i) _ here
    intro j h
    exact inside _ (r.below.space j |>.mpr (by
      have e := (r.calendar.child r.positive i j).mp h
      change R.ofAxis j = k
      rw [← z.belongs,e]
      exact i.prop))
  obtain ⟨b,h,t,e,a',order⟩ := Ivory.completed_in_order r r' v l
    (fun i => (parts i).1) (fun i => (parts i).2) a ord
  exact ⟨_,.add r' new h b (same.width ▸ sized) order,t,e,a'⟩

end NR15.Flag.Aux
