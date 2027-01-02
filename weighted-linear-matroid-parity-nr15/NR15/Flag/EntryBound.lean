import NR15.Flag.EntryPale

/-! The immutable leaf dictionary and the four extra levels
of the tag bound suffice for all pale additions simultaneously. -/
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


theorem fringe_light {j : Fin N} (e : j ∈ Fold.Body b₀ a \ Fold.Core b₀ a) :
    j ∈ Fold.Light b₀ a := by
  obtain ⟨p,q⟩ := mem_sdiff.mp e
  exact mem_filter.mpr ⟨p,fun _ h z => q (h.1.2 z)⟩

theorem pale_count (h : Layout b₀ a I) : I.1 ≤ #(Fold.Light b₀ a) := by
  have p : #(univ : Finset (Fin I.1)) ≤ #(Fold.Light b₀ a) :=
    card_le_card_of_injOn h.pin (fun j _ => fringe_light (h.spec j).1.1) h.one.injOn
  simpa using p

theorem pale_full (h : Layout b₀ a I) : I.1 ≤ N :=
  (pale_count h).trans (by simpa using card_le_univ (Fold.Light b₀ a))

theorem four (b₀ : Level.Sound N x) (a : Fold.Slot x) : 4 ≤ limit b₀ a :=
  le_trans (show 4 ≤ tax b₀ a from (show 4 ≤ 18 from by decide).trans (Nat.le_add_right _ _))
    (single_le_sum (f:=tax b₀) (fun _ _ => Nat.zero_le _) (own_tax b₀ a))

def advance (N n : ℕ) := n + 4*N+4

include record r light a₀ pre calendar grows room leaves
theorem Delivered.placed :
    ∃ (D : Ledger F N (Fin m)) (src : ℕ → Fin m),
      AtCell x y s (Fold.top a) (Fold.hub r.sound a) D ∧
      Batch.Shape d D (V₁) src ∧
      Bundle.Resides D (Batch.run (V₁)).1.1 Fin.val (Batch.run (V₁)).1.2
        (advance N n) (limit r.sound a) := by
  have h : Bundle.Resides d (Batch.handle (V₁)).1 Fin.val (Batch.old (V₁))
      (Batch.base (V₁)) (limit r.sound a-4) := record.expand
  obtain ⟨D,src,e,g,t⟩ := Slip.ready r (X:=(X₁)) rfl h.toStores h.bound (record.replayed pre)
    a₀ record.cell light.white light.binary calendar grows
  have q : m ≤ n := (le_max_right _ _).trans room
  have y := leaves.grow record.grows (q.trans (Nat.le_add_right _ _))
  have j : ∀ i < Batch.pairs (V₁), TagTree.Valid (Batch.old (V₁))
      (Batch.base (V₁)) (src i).val {(src i).val} 2 := by
    intro i _
    exact TagTree.Valid.leaf (y _ (src i).isLt)
      ((src i).isLt.trans_le (q.trans (Nat.le_add_right _ _)))
  refine ⟨D,src,e,g,(Batch.resides h g j t).grow (fun _ _ => rfl) ?_ ?_⟩
  · have v := pale_full a₀
    change n+2*N + 2*I.1 ≤ advance N n
    unfold advance; omega
  exact (Nat.sub_add_cancel (four r.sound a)).le

end Bottom
end NR15.Flag.Ordered
