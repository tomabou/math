import NR15.Flag.PaleDetails

/-! Physical coordinates, label and price of a satellite in the
anonymous output table. -/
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

namespace Shift
include r u start stop here stays little v t₁ pos

theorem writes : Creates o V src n := by
  obtain ⟨j,l,p₀,s₀,w,h₁,h₂,h₃⟩ := detail little o
  have t := room start stop here
  have d := v.data ⟨n,t₁⟩ _ pos
  simp only [gate_eq u start stop here stays (other o),p₀,← here] at d
  obtain ⟨values,salary,_,_,id⟩ := d
  have sr : l = src n := Fin.ext (s₀.symm.trans (id (by rw [s₀]; exact l.isLt)))
  refine ⟨by rw [v.amount];exact t₁,?_,?_,by rw [h₂,sr],?_,?_,?_⟩
  · rw [values]; exact Batch.axis
  · rw [values,h₁]; exact Batch.axis
  · rw [salary]
    exact u.outer.price t r.sums r.sound.own
  · rw [salary]
    exact u.outer.price (u.enters t (zoneOf o)).1 r.sums r.sound.own
  · rw [salary,h₃]; rfl

include seen h₀ in
theorem reads : Seen o d₀ (Batch.handle V) (Batch.row V n).1 := by
  obtain ⟨j,l,p₀,s₀,w,h₁,h₂,h₃⟩ := detail little o
  have t := room start stop here
  have d := v.data ⟨n,t₁⟩ _ pos
  have read := seen ⟨n,t₁⟩ _ pos
  simp only [gate_eq u start stop here stays (other o),p₀,← here,Nat.add_sub_cancel] at d read
  have l₀ := u.beneath t (zoneOf o) (u.enters t _)
  have l₁ := u.beneath t (zoneOf o) w
  have stem := supported start stop here h₀
  refine ⟨d.2.2.1.trans (Probe.trial_read u r.known t l₀),?_,?_,?_,?_⟩
  · rw [h₁]; exact d.2.2.2.1.trans (Probe.trial_read u r.known t l₁)
  · intro i y; exact (read i y).1.trans (Probe.trial_value u r.known t (stem i))
  · intro i y; exact (read i y).2.1.trans (Probe.pair_value u r.known t l₀ (stem i))
  intro i y
  rw [h₁]
  exact (read i y).2.2.trans (Probe.pair_value u r.known t l₁ (stem i))

end Shift
end Pale
end NR15.Flag.Ordered

