import NR15.Flag.RibbonRoll

/-! Installing one layer from the two projected contact arrays. -/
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

namespace Pale
variable {a : Fold.Slot x} {b₀ : Level.Sound N x} {I : Ids}
  (u : Release x A τ f pay y g T z q)
  (start : Fold.top a ≤ g) (stop : g < Fold.bot a) (here : R.hub k = Fold.hub b₀ a)
  {b : ↥(TF.Children z k)} (stays : z.hubs.hub b.val = R.hub k)
  {l : ↥(TF.Children z k)} (gone : l ≠ b)
  (z₀ : Layout b₀ a I)
  [Fintype U]
  {e : ↥(TF.Children z k) → Ledger F N (Fin m)}
  {d₀ : Ledger F N (Fin m)}


variable {V : Batch.Input F} {src : ℕ → Fin m} {n : ℕ}
  (little : ∀ l : ↥(TF.Children z k), l ≠ b →
      Dyad M x s (g+1) (z.hubs.hub l.val) (e l))

variable (v : Filled M b₀ a I V src)
    (h₀ : AtCell x y s (Fold.bot a) (Fold.hub b₀ a) d₀)
    (seen : Readings M b₀ a I V d₀)
    (o : Pair e b)
    (t₁ : n < I.1)
    (pos : I.2 n = (z.hubs.hub (zoneOf o).val).val)

variable (st : Bundle.Stores d₀ (Batch.handle V).1)
    (white : ∀ i : Fin N, Level.count x ≤ i.val → s i = -1)
    (binary : ∀ i, s i = 1 ∨ s i = -1)
    (active : AtCell x y s (g+1) (R.hub k) d)
    (part : Installed d₀ d V src (z₀.cut (g+1)) (I.1-z₀.cut (g+1))
      (wageOn N x (g+1) (R.hub k)))



variable {V₀ : Type} [AddCommGroup V₀] [Module F V₀]
    {E : ℕ → (Fin N → F) →ₗ[F] V₀}
    {B : Wedge.Form F V₀}
    {W : Fin d₀.n → V₀}


variable (sent : Sent x b₀ a I B E d₀ W V)
    (remote : Shadow.Remote B (E (g+1)) z.hubs)
    (lift : Lifts z b d₀ (Batch.seat V) W (E (g+1)))

namespace Shift
include r u start stop here stays v sent remote lift st white binary active part in
theorem append :
    ∃ D : Ledger F N (Fin m), Addition M x A τ f pay s y g (R.hub k) d D ∧
      Installed d₀ D V src (z₀.cut g) (I.1-z₀.cut g) (wageOn N x g (R.hub k)) := by
  obtain ⟨e,live,out,t₀⟩ := deck r u start stop here stays active
  have eq₀ := room start stop here
  have own := r.sound.own
  have sum := r.sums
  have ok (i) := AtCell.retrieve own sum u.outer u.next (out i)
  have small := fun l g => (t₀ l g).single
  obtain ⟨o,g₀⟩ := ranked u start stop here stays z₀ small
  have t : Installed d₀ (e b) V src (z₀.cut g + z₀.spanAt g)
      (I.1-z₀.cut (g+1)) (charge z k) := by
    have eq : wageOn N x (g+1) (R.hub k) = charge z k := u.outer.price eq₀ sum own
    rw [live,z₀.width,← eq]; exact part
  have fixed (i) : z₀.cut g + (o.order i).val < I.1 := by
    have q := z₀.bounded (g+1)
    have m := z₀.width g
    omega
  have broad := u.member eq₀ (by rw [here]; exact Fold.wide start stop.le)
  obtain ⟨w,sane,tail,_,_,step⟩ :=
    o.addPairBatch u.data u.active u.calendar u.safe broad (fun i => (ok i).1)
      (fun i => (ok i).2) stays (narrow u start stop here stays white) binary st t
      (fun i => writes r u start stop here stays t₀ v i (fixed i) (g₀ i))
      (fun i => projectedRead r u start stop here stays t₀ v i (fixed i) (g₀ i)
        sent remote out lift t)
      small
  refine ⟨w.result,?_,?_⟩
  · rw [← live]
    exact .add ⟨u,broad,eq₀,binary,own,sum,out⟩ t₀ sane w (Nat.le_add_left _ _)
      (fun i => by rw [tail,Nat.add_sub_cancel])
  have eq : wageOn N x g (R.hub k) = p (R.hub k) := u.slice.price eq₀.le sum own
  rw [eq,show I.1 - z₀.cut g = z₀.spanAt g + (I.1 - z₀.cut (g+1)) by
    have h := z₀.width g;have := z₀.bounded (g+1); omega]
  exact step

end Shift
end Pale
end NR15.Flag.Ordered


