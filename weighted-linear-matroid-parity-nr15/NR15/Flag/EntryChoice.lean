import NR15.Flag.EntryTiny

/-! Choosing all child ledgers together with their replay witnesses. -/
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
variable (c : Bottom r.sound a A τ f pay y T z q k)
    {b l : ↥(TF.Children z k)} {a' : Fold.Slot x}
    [Fintype U] {W : Fold.Slot x → ℕ} {U₀ : Mem Card}
    (children : ∀ a', Fold.Child r.sound a a' →
      Available x y s (Fold.top a') (Fold.hub r.sound a') (U₀ a'.val) Z n (W a'))
local notation "b₁" => (Prod.mk M (Fin.val a))

variable {C : ↥(TF.Children z k) → Ledger F N (Fin m)}
    {θ₀ : ∀ l, (C l).Slot → Fin N} 
    (mounted : ∀ l, Manifest x y s (Fold.bot a+1) (tip l) (C l)
      (fromBook (M,a.val) U₀ (name l)) Z n (amount r a z k W l) (θ₀ l))
    (best : Best r.sound a z k b)
    {o : TF.Cells C}
local notation "D₁" => ((M,a.val),n,U₀)


variable {ξ : Fold.Slot x → BasisAt F N} {γ : Fold.Slot x → TagAt N}
    {ψ : BasisAt F N}
    (printed : ∀ a', Fold.Child r.sound a a' →
      Printed x y s (Fold.top a') (Fold.hub r.sound a') (U₀ a'.val) Z n (W a') (ξ a') (γ a'))

structure Frontier (b₀ : Level.Sound N x) (a : Fold.Slot x)
    (ξ : Fold.Slot x → BasisAt F N) (ψ : BasisAt F N) : Prop where
  below : ∀ a', Fold.Child b₀ a a' → ¬ Fold.Heavy b₀ a a' →
    ∀ j ∈ Fold.Body b₀ a', ψ j = ξ a' j
  tiny : ∀ j ∈ Fold.Core b₀ a, (¬∃ a', Fold.Child b₀ a a' ∧ j ∈ Fold.Body b₀ a') →
    ψ j = axis F j

def Matches (b₀ : Level.Sound N x) (a : Fold.Slot x)
    (ξ : Fold.Slot x → BasisAt F N) (γ : Fold.Slot x → TagAt N) (l : ↥(TF.Children z k))
    (d : Ledger F N (Fin m)) (θ : d.Slot → Fin N) (u : Card) :=
  (∀ a', Fold.Child b₀ a a' → Fold.hub b₀ a' = tip l →
    Describes (tip l) d θ u (ξ a') (γ a')) ∧
  (¬z.hubs.Broad l.val → ∀ j, Ledger.touch (tip l) d j = axis F (θ j))

include r c printed light leaves room
theorem provision (l : ↥(TF.Children z k)) :
    ∃ d : Ledger F N (Fin m), ∃ θ,
      Manifest x y s (Fold.bot a+1) (tip l) d
        (fromBook (b₁) U₀ (name l)) Z n (amount r a z k W l) θ ∧
      Matches r.sound a ξ γ l d θ (fromBook (b₁) U₀ (name l)) := by
  by_cases h : z.hubs.Broad l.val
  · obtain ⟨a',d₀,t⟩ := c.lower h
    have e : Fold.hub r.sound a' = tip l := t
    have p := printed _ d₀
    rw [d₀.1,e] at p
    obtain ⟨d,θ,o,y⟩ := p
    rw [amount_eq r c d₀ e,fromBook,index r c d₀ e]
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
    refine ⟨d,θ,o,?_,fun n => (n h).elim⟩
    intro a₁ m n
    have z : a₁ = a' := Fin.ext (Nat.succ.inj ((index r c m n).symm.trans (index r c d₀ e)))
    have v : a₁ = a' := z
    subst a₁
    exact y
  have y₀ : ¬ IndexStack.wide (tip l)
      (Level.cell x (Fold.bot a + 1) (tip l)) := by
    rintro ⟨i,j,m,t,a,b,f⟩
    exact h ⟨i,j,(c.u.child c.room l _).mp m,(c.u.child c.room l _).mp t,a,b,f⟩
  have t : l.val ∈ z.boss ⁻¹' T := by
    change z.boss l.val ∈ T
    rw [l.prop]; exact c.live
  obtain ⟨d,b,v⟩ := c.u.calendar.short r (Calendar.lower c.u.data c.u.calendar c.u.safe)
    c.u.outer c.u.next t (c.u.enters c.room l).1 y₀
  obtain ⟨θ,p,e⟩ := b.concrete light leaves room v r.same
  rw [amount_zero r c h,fromBook,leaves_only r c h]
  simp only [ite_true,depth_at r c]
  exact ⟨d,θ,p,(fun _ m n => (h (c.large m n)).elim),fun _ => e⟩

end Bottom
end NR15.Flag.Ordered
