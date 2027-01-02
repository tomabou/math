import NR15.Flag.EntryOutlet

/-! Close the tape of a single slot including all pale extras.
The free range of addresses is independent of any choices. -/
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


include hit in
theorem Delivered.silent (u : Bool) (Y : Mem F) (j : ℕ)
    (q : ¬Script.marked (Bundle.active B u) j) (w : j < n+N ∨ n+2*N ≤ j) :
    Script.change (Bundle.active B u) Y j = Y j := by
  have h := (hit.size.trans_le (full_count _ _))
  exact hit.quiet u Y j q (by omega)

include record r light a₀ pre calendar grows room leaves
theorem Delivered.finish :
    ∃ D : Ledger F N (Fin m), ∃ θ,
      Solved r.sound a y s n U₀ Z ξ γ ψ (finalSlot (M,a.val,I) n B Y₀) D P₀ θ := by
  have st : Bundle.Resides d (Batch.handle (V₁)).1 Fin.val (Batch.old (V₁))
      (Batch.base (V₁)) (limit r.sound a-4) := record.expand
  obtain ⟨D,src,v,z,h⟩ := Delivered.placed r light leaves room a₀ record pre calendar grows
  obtain ⟨θ,f⟩ := r.position h.toStores light v calendar grows
  rw [← swatch_eq r] at f
  unfold finalSlot
  simp only [room_eq r]
  refine ⟨D,θ,⟨v,h,f⟩,?_,r.complete v calendar grows,record.pack,?_,Nat.mul_le_mul_left _
    (pale_count a₀),?_,?_,record.silent,?_⟩
  · intro i p
    exact (Batch.keeps (Batch.bundle (V₁)) i
      (show i < n+2*N from by omega)).trans (record.grows i (by omega))
  · intro j e
    exact pair_support (B:=B) (Y₀:=Y₀) (n:=n) r a₀ calendar grows e
  · intro u
    exact Batch.flow (x:=(V₁)) (record.flow u) (show n+N ≤ n+2*N from by omega)
  · intro u
    have c := Batch.charge (x:=(V₁)) (record.charged u)
    have m : spending r.sound a u + (if u then 0 else Batch.width (V₁)) ≤
        budgetAt r.sound a u := by
      unfold budgetAt
      apply Nat.add_le_add_left
      cases u
      · exact Nat.mul_le_mul_left _ (pale_count a₀)
      exact le_rfl
    exact ⟨c.made.trans m,c.changes.trans m,c.effort.trans (Nat.cast_le.mpr m)⟩
  intro u φ M₀ t g
  obtain ⟨a,b⟩ := record.apply u φ M₀ t
  refine ⟨a,Batch.reads st z b ?_⟩
  intro h j k
  have q : ¬Script.marked (Bundle.active B u) (n+2*N+j) :=
    fun w => (show n+N ≤ n+2*N+j from by omega).not_gt ((record.flow u).after _ w).2
  exact (record.silent u M₀ _ q (Or.inr (by omega))).trans (g h j k)

end Bottom
end NR15.Flag.Ordered
