import NR15.Flag.EntryLight

/-! A left transformation, followed by a transposed right
transformation, supplies every side query. -/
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

def trialProbe (N : ℕ) (w : Place F) :=
  Probe.row N (Probe.trialAt w.1.1 (depth w) (pivot w))
def pairProbe (w : Place F) (X : Fin N → F) :=
  Probe.row N (fun i => Probe.row N (Probe.pairAt w.1.1 (depth w) i) X)

include r c mounted

theorem internal (o : TF.Cells C) (i : Fin N) (h : TF.coords C o i ≠ 0) :
    i ∈ Level.cell x (Fold.bot a) (R.hub k) := by
  apply c.u.beneath c.room o.1
  rcases o with ⟨l,_|j⟩
  · have e : i = tip l := by_contradiction fun t => h
      (show axis F (tip l) i = 0 by simp [axis,t])
    exact e.symm ▸ c.u.enters c.room l
  exact (mounted l).valid.zone j i h

theorem top_at (j : TF.Cells C) :
    trialProbe N (b₁) (TF.coords C j) = TF.start C j := by
  rw [trialProbe,pivot_at r c,depth_at r c]
  exact Probe.trial_value c.u r.known c.room (internal r c mounted j)

theorem right_at (o : TF.Cells C) (i : Fin N)
    (h : i ∈ Level.cell x (Fold.bot a) (R.hub k)) :
    Probe.row N (Probe.pairAt M.1 (Fold.bot a) i.val) (TF.coords C o) =
      (contact z).val (axis F i) (TF.coords C o) := by
  apply Probe.restricted
  intro j m
  exact Probe.pair_read c.u r.known c.room h (internal r c mounted o j m)

theorem both_at (o j : TF.Cells C) :
    pairProbe (b₁) (TF.coords C o) (TF.coords C j) = TF.input C j o := by
  rw [pairProbe,depth_at r c]
  apply Probe.restricted (φ:=(contact z).val.flip (TF.coords C o))
  intro i t
  exact right_at r c mounted _ _ (internal r c mounted _ _ t)

end Bottom
end NR15.Flag.Ordered
