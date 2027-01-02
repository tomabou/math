import NR15.Flag.RibbonOpen
import NR15.Flag.RibbonAttach
/-! Input to the pale numerical kernel. Contact readings are
taken directly on the two fresh axes, at their entrance depth. -/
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


open TF

variable {V₀ : Type} [AddCommGroup V₀] [Module F V₀]
    {E : ℕ → (Fin N → F) →ₗ[F] V₀}
    {B : Wedge.Form F V₀}
    {W : Fin d₀.n → V₀}

def Sent (x : Cabinet F) (b₀ : Level.Sound N x) (a : Fold.Slot x) (I : Ids)
    (B : Wedge.Form F V₀) (E : ℕ → (Fin N → F) →ₗ[F] V₀)
    (d₀ : Ledger F N (Fin m)) (W : Fin d₀.n → V₀) (V : Batch.Input F) :=
  ∀ t : Fin I.1, ∀ i : Fin N, I.2 t.val = i.val →
    let l := Fold.gate b₀ a i
    let z := Batch.row V t.val
    Measured B d₀ (Batch.seat V) z.2.2.1 W (Batch.handle V) z.1
      (E l (Batch.axisAt F N z.2.1.1)) (E l (Batch.axisAt F N z.2.1.2.1))
      z.2.2.2.1 z.2.2.2.2

variable (sent : Sent x b₀ a I B E d₀ W V)
    (remote : Shadow.Remote B (E (g+1)) z.hubs)
    (live : ∀ i, AtCell x y s (g+1) (z.hubs.hub i.val) (e i))
    (lift : Lifts z b d₀ (Batch.seat V) W (E (g+1)))
    {j₀ j₁ : ℕ}
    (ins : Installed d₀ (e b) V src j₀ j₁ (charge z k))

namespace Shift
include r u start stop here stays little v t₁ pos sent remote live lift ins in
theorem projectedRead : Projected o (Batch.handle V) (Batch.row V n).1 := by
  have f := writes r u start stop here stays little v o t₁ pos
  have h := sent ⟨n,t₁⟩ _ pos
  simp only [gate_eq u start stop here stays (other o)] at h
  rw [f.pivot,f.left,f.right,f.blank,f.arm] at h
  obtain ⟨j,l,p₀,s₀,w,h₁,h₂,h₃⟩ := detail little o
  have t := room start stop here
  have d := v.data ⟨n,t₁⟩ _ pos
  simp only [gate_eq u start stop here stays (other o),p₀,← here,Nat.add_sub_cancel] at d
  have l₀ := u.beneath t (zoneOf o) (u.enters t _)
  have l₁ := u.beneath t (zoneOf o) w
  refine Measured.project u.calendar
    (fun i => ((live i).retrieve r.sound.own r.sums u.outer u.next).1)
    stays ins remote u.data.clean lift (d.2.2.1.trans (Probe.trial_read u r.known t l₀)) ?_ h
  rw [h₁]
  exact d.2.2.2.1.trans (Probe.trial_read u r.known t l₁)

end Shift
end Pale
end NR15.Flag.Ordered

