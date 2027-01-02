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

variable (off : ∀ l, l ≠ b → Manifest x y s (Fold.bot a+1) (tip l) (C l)
      (fromBook (M,a.val) U₀ (name l)) Z n (amount r a z k W l) (θ₀ l))
    (tiny : (C b).n = 0) (home : θ₀ b none = tip b)

include r c off tiny home

theorem pre_home (j : TF.Cells C) :
    z.hubs.ofAxis (placeOf θ₀ j) = j.1.val := by
  rcases j with ⟨l,o⟩
  by_cases w : l = b
  · subst l
    cases o with
    | none => exact (congrArg z.hubs.ofAxis home).trans (z.hubs.own _)
    | some u => exact (Nat.not_lt_zero _ (u.isLt.trans_eq tiny)).elim
  exact (c.u.child c.room l _).mp ((off l w).pos.inside _)

theorem pre_inject : Function.Injective (placeOf θ₀) := by
  have own := pre_home r c off tiny home
  rintro ⟨l,i⟩ ⟨k,j⟩ m
  have e : l = k := Subtype.ext ((own ⟨l,i⟩).symm.trans
    ((congrArg z.hubs.ofAxis m).trans (own ⟨k,j⟩)))
  subst k
  congr 1
  by_cases w : l = b
  · subst l
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some u => exact (Nat.not_lt_zero _ (u.isLt.trans_eq tiny)).elim
    | some u => exact (Nat.not_lt_zero _ (u.isLt.trans_eq tiny)).elim
  exact (off l w).pos.inj m

theorem pre_bound : Fintype.card (TF.Cells C) ≤ #(Fold.Core r.sound a) := by
  rw [← card_univ,← card_image_of_injective _ (pre_inject r c off tiny home)]
  apply card_le_card
  intro j g
  obtain ⟨u,_,rfl⟩ := mem_image.mp g
  exact (mem_filter.mp ((c.cell u.1).mpr (pre_home r c off tiny home u))).1

include same₀ in
theorem pre_size : Foam.amount boat₀ ≤ #(Fold.Core r.sound a) := by
  have e : DNS.Stack.Lists (Foam.index boat₀) (DNS.names (name (z:=z) (k:=k))) :=
    listed r c
  simp only [Foam.amount,Flatten.key,e.sum_names distinguish (fun i => Foam.take (boat₀,i)+1)]
  refine le_trans ?_ (pre_bound r c off tiny home)
  change _ ≤ Fintype.card (Σ i, Option (Fin (C i).n))
  rw [Fintype.card_sigma]
  apply sum_le_sum
  intro i _
  rw [Fintype.card_option,Fintype.card_fin]
  apply Nat.succ_le_succ
  unfold Foam.take
  split
  · exact Nat.zero_le _
  next h =>
    have y : i ≠ b := fun t => h ((congrArg name t).trans same₀.symm)
    exact (off i y).stores.len.le

include light best in
theorem pre_width (d : Bool) :
    let S := Finset.univ.filter (fun j : TF.Cells C =>
      j.1 ≠ b ∧ (d = false ∨ TF.charcoal C j = true))
    #S ≤ #(Ridge.fringe r.sound a d) := by
  apply card_le_card_of_injOn (placeOf θ₀) _ (pre_inject r c off tiny home).injOn
  intro j u
  obtain ⟨m,v⟩ := (mem_filter.mp u).2
  have w := c.side best (pre_home r c off tiny home j) m
  cases d
  · exact w
  refine mem_filter.mpr ⟨w,?_⟩
  have g : s (placeOf θ₀ j) = TF.tones C j := by
    rcases j with ⟨l,_|i⟩
    · exact congrArg s (off l m).pos.pivot
    exact (light _).trans ((off l m).pos.color _).symm
  by_contra! t
  have y := g.trans (of_decide_eq_true (v.resolve_left (by decide)) : TF.tones C j = 1)
  rw [light.white _ t] at y
  norm_num at y

end Bottom
end NR15.Flag.Ordered
