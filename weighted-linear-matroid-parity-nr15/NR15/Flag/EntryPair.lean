import NR15.Flag.EntryBound

/-! Every coordinate consulted by a new pale arm belongs to
the slot's fresh light part. Both endpoints of a physical pair
lie in exactly the same broad cells. -/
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
      Available x y s (Fold.top a') (Fold.hub r.sound a') (U₀ a'.val) Z n (limit r.sound a'))
local notation "b₁" => (Prod.mk M (Fin.val a))

variable {C : ↥(TF.Children z k) → Ledger F N (Fin m)}
    {θ₀ : ∀ l, (C l).Slot → Fin N} 
    (mounted : ∀ l, Manifest x y s (Fold.bot a+1) (tip l) (C l)
      (fromBook (M,a.val) U₀ (name l)) Z n (amount r a z k (limit r.sound) l) (θ₀ l))
    (best : Best r.sound a z k b)
    {o : TF.Cells C}
local notation "D₁" => ((M,a.val),n,U₀)


variable {ξ : Fold.Slot x → BasisAt F N} {γ : Fold.Slot x → TagAt N}
    {ψ : BasisAt F N}
    (printed : ∀ a', Fold.Child r.sound a a' →
      Printed x y s (Fold.top a') (Fold.hub r.sound a') (U₀ a'.val) Z n (limit r.sound a') (ξ a') (γ a'))

variable (link : ∀ l, Matches r.sound a ξ γ l (C l) (θ₀ l)
      (fromBook (M,a.val) U₀ (name l)))
    (past : Frontier r.sound a ξ ψ)

variable {Y : ProbeData F}
    (probes : Probed r.sound a n ξ γ ψ M Y)
    (chosen : select (M,a.val) = name b)
local notation "G₁" => requestAt (D₁) Y Z

variable {J : Relay.Solver F} (ok : NR15.Root.TF.Sound F J)
    {B : Bundle.Block F}

variable {I : Ids} {P₀ : Bundle.Packet}
    (hit : Delivered b₀ a y s n U₀ Z ξ γ ψ B d P₀)
    {Y₀ : Grid F}
open Pale

variable (a₀ : Layout r.sound a I)
    (record : Delivered r.sound a y s n U₀ Z ξ γ ψ B d P₀)
    (pre : prePale r.sound a n ξ γ ψ M I Y₀)
    (calendar : Begins x A τ f pay s y 0) (grows : Growing N x 0)
local notation "X₁" => paleArray (M,a.val,I) N n B Y₀
local notation "V₁" => Slip.plan (X₁)


include r calendar grows
theorem paired_cell (e : IndexStack.wide j (Level.cell x g j))
    {l : Fin N} (w : τ.name i = τ.name l) (u : i ∈ Level.cell x g j) :
    l ∈ Level.cell x g j := by
  have v := grows _ (Nat.zero_le _) _ e
  obtain ⟨U,H,hU,D,R,p,h,P,T,z,q,a⟩ := calendar g (Nat.zero_le _) ⟨_,v⟩
  obtain ⟨_,root⟩ := a.data.visible
  have m : R.ofAxis l = R.ofAxis i :=
    (home_iff _ _ _).mp (root.covers l _ (congrArg τ.snd w.symm))
  have y := a.slice.identifies u
  rw [← y] at v ⊢
  exact (a.slice.agrees v.le).mpr m

theorem pair_light (u : i ∈ Fold.Body r.sound a \ Fold.Core r.sound a) :
    ∃ j ∈ Fold.Light r.sound a, Fold.Panel.peer M i.val = j.val := by
  obtain ⟨j,m,_,e⟩ := r.peer i
  obtain ⟨l,b⟩ := mem_sdiff.mp u
  have d := Fold.depth r.sound a
  refine ⟨j,fringe_light (mem_sdiff.mpr ⟨Fold.in_body.mpr
    (paired_cell r calendar grows (Fold.wide le_rfl d) e (Fold.in_body.mp l)),?_⟩),m⟩
  exact fun p => b (Fold.in_core.mpr (paired_cell r calendar grows (Fold.wide d le_rfl)
    e.symm (Fold.in_core.mp p)))

include a₀
theorem pair_support {w : ℕ} (h : w < Batch.width (V₁)) :
    (∃ i ∈ Fold.Light r.sound a, ((Batch.run (V₁)).2 w).2.1 = i.val) ∧
    (∃ i ∈ Fold.Light r.sound a, ((Batch.run (V₁)).2 w).2.2 = i.val) := by
  have e : w/2 < I.1 := by change w < 2*I.1 at h; omega
  obtain ⟨i,v,p⟩ := a₀.hit ⟨_,e⟩
  obtain ⟨j,t,b⟩ := pair_light r calendar grows v.1
  have g : (Batch.run (V₁)).2 w = Batch.code (Batch.bundle (V₁)) w :=
    tab_in _ _ h
  rw [g]
  have z := Slip.row (X:=(X₁)) (j₀:=w/2) e
  change (∃ i ∈ Fold.Light r.sound a, (Batch.row (V₁) (w/2)).2.1.1 = i.val) ∧
    (∃ i ∈ Fold.Light r.sound a, (Batch.row (V₁) (w/2)).2.1.2.1 = i.val)
  rw [z]
  exact ⟨⟨i,fringe_light v.1,p⟩,⟨j,t,(congrArg (Fold.Panel.peer M) p).trans b⟩⟩

end Bottom
end NR15.Flag.Ordered
