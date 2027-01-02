import NR15.Flag.WarmPrior
import NR15.Flag.WarmLimit
import NR15.Flag.AuxRelation
import NR15.Flag.VesselSupply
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


open NR15.Tier NR53.Packing Bottom
variable {a : Fold.Slot x} {a' : Fold.Slot y} {P₀ P₁ : Fold.Panel F}
    (r : Profile P₀ x τ f) (r' : Profile P₁ y τ' f')
    (c : Bottom r.sound a A τ f pay Y T z q k)
    (c' : Bottom r'.sound a' A' τ' f' pay' Y' T' z' q' k')
    {I : ChildrenAt z k ≃ ChildrenAt z' k'}
    {u l : ChildrenAt z k} {a₁ : Fold.Slot x} {a₂ : Fold.Slot y}
    (v : Relation z k z' k' σ I)
    {w : Log} {hit : Set (Fin N)}
    (g₀ : Growing N x 0) (a₀ : Retained x y w σ hit)
    (t : Ridge.Lift r.sound r'.sound w σ a a')
    {n n' : ℕ} {H₀ H₁ : Mem Card} {w₀ w₁ : Wharf.Route}
    (leg : Legs x w σ P₀ P₁ w₀.1 w₁.1)
local notation "p₀" => (Profile.sound r)
local notation "p₁" => (Profile.sound r')
local notation "boat₀" => ((((P₀,Fin.val a),n,H₀),w₀) : Wharf.Form F)
local notation "boat₁" => ((((P₁,Fin.val a'),n',H₁),w₁) : Wharf.Form F)
local notation "j₀" => (tip l)
local notation "j₁" => (tip (I l))

namespace Relation

include c c' r r' v g₀ a₀ t

theorem descendants (h : z.hubs.Broad l.val) :
    ∃ u u', Fold.Child p₀ a u ∧ Fold.Child p₁ a' u' ∧ Fold.hub p₀ u = j₀ ∧
      Fold.hub p₁ u' = j₁ ∧ Ridge.Lift p₀ p₁ w σ u u' := by
  obtain ⟨u,f,g⟩ := c.lower h
  obtain ⟨u',e⟩ := Ridge.relocate p₀ p₁ g₀ a₀ (t.child_kept p₀ p₁ g₀ a₀ f)
  refine ⟨u,u',f,t.child p₀ p₁ g₀ a₀ f e,g,?_,e⟩
  rw [e.pin,g]
  exact (v.heads l).symm

theorem solitary (h : ¬z.hubs.Broad l.val) :
    ¬z'.hubs.Broad (I l).val := by
  intro e
  obtain ⟨u',f',g'⟩ := c'.lower e
  obtain ⟨u,f,e₀⟩ := t.child_back p₀ p₁ g₀ a₀ f'
  have eq := e₀.pin.symm.trans (g'.trans (v.heads l))
  exact h (c.large f (v.inj (c.site.mp (f.2 (Fold.home _ _)))
    (c.site.mp (c.identity l)) eq))

theorem money (l : ChildrenAt z k) :
    amount r a z k (limit p₀) l ≤ amount r' a' z' k' (limit p₁) (I l) := by
  by_cases h : z.hubs.Broad l.val
  · obtain ⟨u,u',f,f',g,g',e⟩ := descendants r r' c c' v g₀ a₀ t h
    rw [amount_eq r c f g,amount_eq r' c' f' g']
    exact e.tags p₀ p₁ g₀ a₀
  rw [amount_zero r c h];exact Nat.zero_le _

include leg
theorem hub_code :
    Epoch.raw w₁.1 (name (I l)) = Epoch.raw w₀.1 (name l) := by
  have y : j₁ = σ j₀ := v.heads l
  rw [name,y]
  exact leg.raw _ (t.survives p₀ p₁ g₀ a₀ (Fold.shrink p₀ a (c.identity l)))

theorem records
    (available : ∀ u u', Fold.Child p₀ a u → Fold.Child p₁ a' u' →
      Fold.hub p₀ u = j₀ → Ridge.Lift p₀ p₁ w σ u u' → (H₁ u'.val).1 = (H₀ u.val).1) :
    Wharf.PriorMatch boat₀ boat₁ (name l) (name (I l)) := by
  have eq : j₁ = σ j₀ := v.heads l
  change Wharf.PriorMatch boat₀ boat₁ (j₀).val (j₁).val
  rw [eq]
  by_cases h : z.hubs.Broad l.val
  · obtain ⟨u,u',f,f',g,g',e⟩ := descendants r r' c c' v g₀ a₀ t h
    exact Wharf.slotted (index r c f g) (by rw [← eq];exact index r' c' f' g')
      (available _ _ f f' g e)
  have h₀ : ¬ IndexStack.wide j₀ (Level.cell x (Fold.bot a+1) j₀) := by
    rintro ⟨i,j,m,h',b,y,z₁⟩
    exact h ⟨i,j,(c.u.child c.room l _).mp m,(c.u.child c.room l _).mp h',b,y,z₁⟩
  have e : l.val ∈ z.boss ⁻¹' T := by
    change z.boss l.val ∈ T
    rw [l.prop]; exact c.live
  obtain ⟨_,⟨j,m,o,_,s,_⟩,_⟩ := c.u.calendar.short r (Calendar.lower c.u.data c.u.calendar c.u.safe)
    c.u.outer c.u.next e (c.u.enters c.room l).1 h₀
  have b₀ : j ∈ Fold.Core p₀ a := (mem_filter.mp
    ((c.cell l).mpr ((c.u.child c.room l _).mp s))).1
  exact Wharf.unlisted p₀ p₁ g₀ a₀ t leg r.same r'.same (depth_at r c)
    (depth_at r' c') (c.identity l) b₀ o (leaves_only r c h)
    (by rw [← eq]; exact leaves_only r' c' (solitary r r' c c' v g₀ a₀ t h))

end Relation
end NR15.Flag.Aux
