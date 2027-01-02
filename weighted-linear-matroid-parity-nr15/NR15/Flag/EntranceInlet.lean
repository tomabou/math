import NR15.Flag.EntranceDock

/-! A selected address that predates the slot comes from its
unique predecessor. A new selected address is charged to the
corresponding physical light axis with the correct shade. -/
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

variable (link : ∀ l, Matches r.sound a ξ γ l (C l) (θ₀ l)
      (fromBook (M,a.val) U₀ (name l)))
    (past : Frontier r.sound a ξ ψ)

variable {Y : ProbeData F}
    (probes : Probed r.sound a n ξ γ ψ M Y)
    (chosen : select (M,a.val) = name b)
local notation "G₁" => requestAt (D₁) Y Z

structure Inlet (b₀ : Level.Sound N x) (a : Fold.Slot x) (n : ℕ)
    (U₀ : Mem Card) (p : Bundle.Packet) : Prop where
  old : ∀ i j u, Bundle.located p u i j → i < n →
    ∃ a', Fold.Heavy b₀ a a' ∧ Bundle.located (U₀ a'.val).1 u i j
  new : ∀ i j u, Bundle.located p u i j → n ≤ i →
    ∃ k ∈ shade x (Fold.Light b₀ a) u, i = n+k.val

include r c light mounted link past

theorem inlet (b : ↥(TF.Children z k)) :
    Inlet r.sound a n U₀ (stand (D₁) (name b)) := by
  have y := (mounted b).stores
  have e (j : ℕ) (v : j < Bundle.count (stand (D₁) (name b))) : j < (C b).n :=
    v.trans_eq y.len
  constructor
  · intro i j u v p
    have q := (tabAt r mounted b ⟨j,e j v.1⟩).symm.trans v.2.2
    by_cases t : held (b₁) (name b) = true
    · obtain ⟨a',g,f⟩ := (held_eq r c).mp t
      have w : Bundle.located (fromBook (b₁) U₀ (name b)).1 u i j := by
        refine ⟨v.1,v.2.1,?_⟩
        simp only [number,retained,t,Option.isSome_some,Bool.and_true,ite_true] at q
        exact q
      rw [fromBook,index r c g.1 f] at w
      simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] at w
      exact ⟨_,g,w⟩
    have h : retained (b₁) (⟨b,some ⟨j,e j v.1⟩⟩ : TF.Cells C) ≠ true :=
      fun z => t (Bool.and_eq_true _ _ |>.mp z).1
    rw [number,ite_eq_right h] at q
    exact (p.not_ge (q ▸ Nat.le_add_right n _)).elim
  intro i j u v p
  let l : Fin (C b).n := ⟨j,e j v.1⟩
  let o : TF.Cells C := ⟨b,some l⟩
  have q : number (D₁) θ₀ o = i := (tabAt r mounted b l).symm.trans v.2.2
  have h : retained (b₁) o ≠ true := by
    intro t
    have a := held_old r mounted t
    exact p.not_gt ((show oldId (D₁) o = i from (ite_eq_left t).symm.trans q).symm.trans_lt a)
  have t : held (b₁) (name b) ≠ true := fun g => h (Bool.and_eq_true _ _ |>.mpr ⟨g,rfl⟩)
  rw [number,ite_eq_right h] at q
  refine ⟨_,?_,q.symm⟩
  have m := (default_wire r c mounted link past (o:=o) t).1
  cases u
  · exact m
  have s : Bundle.black (fromBook (b₁) U₀ (name b)).1 l.val = true :=
    v.2.1.resolve_left (by decide)
  have w : (C b).tint l = 1 := (y.color l).trans (by rw [s];rfl)
  exact mem_filter.mpr ⟨m,(dark_iff r light c mounted o).mp (decide_eq_true w)⟩

end Bottom
end NR15.Flag.Ordered
