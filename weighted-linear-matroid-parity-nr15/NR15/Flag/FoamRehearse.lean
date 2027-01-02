import NR15.Flag.FoamOpen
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

variable {Z Z' : TagTree.Array} {n n' v v' : ℕ} {θ : d.Slot → Fin N}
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


open NR15.Flag.Aux.Wharf
variable {p₀ : Route} {r₀ : ℕ}
    (shape : Spec (((M,a.val),n,U₀),p₀) C name b r₀)
    (low : n ≤ beginAt p₀)
local notation "boat₀" => (Prod.mk D₁ p₀)
local notation "row₀" => (cargo boat₀)
local notation "at₀" => (addr boat₀ C Bottom.name)

open Aux NR15.Flag.Numerical

variable {ξ : Mem ℕ} {E : Pullback F N} {X : ∀ l, Fin (C l).n → Fin N → F}
    {D₀ : Fin N → Fin N → F} {e₀ : Bool} {h₁ : ℕ}
    (same₀ : center p₀ = name b)
    (keep₀ : ∀ l, l ≠ b → Bundle.Stores (C l)
      (prior ((M,a.val),n,U₀) (name l)))
local notation "external₀" => (Core.View.externalArms E (Fold.bot a) C b at₀ X)


variable (piles : ∀ a', Fold.Child r.sound a a' →
      Ridge.rank r.sound a' < Ridge.rank r.sound a →
      Available x y s (Fold.top a') (Fold.hub r.sound a') (U₀ a'.val) Z n (W a'))

include r c best

theorem level_below (w : l ≠ b) (g : Fold.Child r.sound a a')
    (t₁ : Fold.hub r.sound a' = tip l) :
    Ridge.rank r.sound a' < Ridge.rank r.sound a := by
  refine lt_of_le_of_ne (Ridge.within_rank g.sub) ?_
  intro e
  exact w (unique (t₁.symm.trans (best.2 _ (Ridge.same_child ⟨g,e.symm⟩))))

include light leaves room piles in
theorem unselected (w : l ≠ b) :
    Available x y s (Fold.bot a+1) (tip l) (fromBook (b₁) U₀ (name l)) Z n
      (amount r a z k W l) := by
  by_cases h : z.hubs.Broad l.val
  · obtain ⟨a',d₀,t⟩ := c.lower h
    have u := piles _ d₀ (level_below r c best w d₀ t)
    rw [d₀.1,t] at u
    rw [amount_eq r c d₀ t,fromBook,index r c d₀ t]
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]; exact u
  have y₀ : ¬ IndexStack.wide (tip l)
      (Level.cell x (Fold.bot a + 1) (tip l)) := by
    rintro ⟨i,j,m,t,a,b,f⟩
    exact h ⟨i,j,(c.u.child c.room l _).mp m,(c.u.child c.room l _).mp t,a,b,f⟩
  have t : l.val ∈ z.boss ⁻¹' T := by
    change z.boss l.val ∈ T
    rw [l.prop]; exact c.live
  obtain ⟨d,b,v⟩ := c.u.calendar.short r (Calendar.lower c.u.data c.u.calendar c.u.safe)
    c.u.outer c.u.next t (c.u.enters c.room l).1 y₀
  rw [amount_zero r c h,fromBook,leaves_only r c h]
  change Available x y s _ _ (tiny M (depth (b₁)+1) _) _ _ _
  rw [depth_at r c]
  exact b.available light leaves room v r.same


include light leaves room piles in
theorem rehearse :
    ∃ C : ↥(TF.Children z k) → Ledger F N (Fin m),
    ∃ θ₀ : ∀ l, (C l).Slot → Fin N,
    (∀ l, l ≠ b → Manifest x y s (Fold.bot a+1) (tip l) (C l)
      (fromBook (M,a.val) U₀ (name l)) Z n (amount r a z k W l) (θ₀ l)) ∧
    (C b).n = 0 ∧ θ₀ b none = tip b := by
  have y₀ (l : ↥(TF.Children z k)) :
      ∃ C : Ledger F N (Fin m), ∃ θ : C.Slot → Fin N,
      (l ≠ b → Manifest x y s (Fold.bot a+1) (tip l) C
        (fromBook (M,a.val) U₀ (name l)) Z n (amount r a z k W l) θ) ∧
      (l = b → C.n = 0 ∧ θ none = tip b) := by
    by_cases w : l = b
    · exact ⟨⟨0,Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0⟩,fun _ => tip b,
        fun h => (h w).elim,fun _ => ⟨rfl,rfl⟩⟩
    obtain ⟨d,u,h⟩ := unselected r light leaves room c best piles w
    exact ⟨d,u,fun _ => h,fun y => (w y).elim⟩
  choose C θ e using y₀
  exact ⟨C,θ,fun l => (e l).1,(e b).2 rfl⟩

end Bottom
end NR15.Flag.Ordered
