import NR15.Flag.WarmSubtable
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

open NR15.Flag.Numerical
variable {Q₀ : Mix.Reg F N} {Q₁ : Mix.Reg F M}
    {π : (Fin N → F) →ₗ[F] (Fin M → F)}

namespace Relation

include c c' r r' v g₀ a₀ t

include leg
theorem served
    (low : ∀ i ∈ Fold.Core p₀ a, WireAt Q₀ Q₁ π (Epoch.raw w₀.1 i.val))
    (available : ∀ u u', Fold.Child p₀ a u → Fold.Child p₁ a' u' →
      Fold.hub p₀ u = j₀ → Ridge.Lift p₀ p₁ w σ u u' →
      (H₁ u'.val).1 = (H₀ u.val).1 ∧
      ∀ i ∈ Crossing.support (H₀ u.val).1 false, WireAt Q₀ Q₁ π i) :
    Wharf.Served Q₀ Q₁ π boat₀ boat₁ (name l) (name (I l)) := by
  refine ⟨records r r' c c' v g₀ a₀ t leg (fun u u' f f' g e => (available u u' f f' g e).1),?_⟩
  intro j a₁
  by_cases h : z.hubs.Broad l.val
  · obtain ⟨u,u',f,f',g,_,e⟩ := descendants r r' c c' v g₀ a₀ t h
    have p := (available _ _ f f' g e).2
    simp only [Wharf.live,Bottom.sizeOfCard,Bottom.prior,Bottom.cardAt,Bottom.fromBook,
      index r c f g,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] at a₁ ⊢
    exact p _ (Bundle.mem_pool.mpr ⟨j,a₁,.inl rfl,rfl⟩)
  have h₀ : ¬ IndexStack.wide j₀ (Level.cell x (Fold.bot a+1) j₀) := by
    rintro ⟨i,j,m,h',b,y,z₁⟩
    exact h ⟨i,j,(c.u.child c.room l _).mp m,(c.u.child c.room l _).mp h',b,y,z₁⟩
  have e : l.val ∈ z.boss ⁻¹' T := by
    change z.boss l.val ∈ T
    rw [l.prop]; exact c.live
  obtain ⟨_,⟨j₂,m,o,_,s,_⟩,_⟩ := c.u.calendar.short r (Calendar.lower c.u.data c.u.calendar c.u.safe)
    c.u.outer c.u.next e (c.u.enters c.room l).1 h₀
  have b₀ : j₂ ∈ Fold.Core p₀ a := (mem_filter.mp
    ((c.cell l).mpr ((c.u.child c.room l _).mp s))).1

  simp only [Wharf.live,Bottom.cardAt,Bottom.fromBook,leaves_only r c h,ite_true,tiny,newborn,
    show Fold.Panel.peer P₀ (name l) = j₂.val from o]
  exact low _ b₀

end Relation
end NR15.Flag.Aux
