import NR15.Flag.PaleRankSide
import NR15.Flag.PublicDyad
import NR15.Flag.PaleBranch

/-! The child ledgers for a single white layer. -/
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

namespace Shift
include u start stop here stays

theorem narrow (white : ∀ i : Fin N, Level.count x ≤ i.val → s i = -1)
    (l : ↥(TF.Children z k)) (gone : l ≠ b)
    (j : Fin N) (own : z.hubs.ofAxis j = l.val) : s j = -1 := by
  have v := current u start stop here stays gone
  have c := (Fold.pale v.1 v.2).2.1
  rw [gate_eq u start stop here stays gone] at c
  exact white j (c j ((u.child (room start stop here) l j).mpr own))

include r in
theorem deck (v : AtCell x y s (g+1) (R.hub k) d) :
    ∃ e : ↥(TF.Children z k) → Ledger F N (Fin m), e b = d ∧
      (∀ l, AtCell x y s (g+1) (z.hubs.hub l.val) (e l)) ∧
      (∀ l, l ≠ b → Dyad M x s (g+1) (z.hubs.hub l.val) (e l)) := by
  have h (l : ↥(TF.Children z k)) :
      ∃ D, (l = b → D = d) ∧ AtCell x y s (g+1) (z.hubs.hub l.val) D ∧
      (l ≠ b → Dyad M x s (g+1) (z.hubs.hub l.val) D) := by
    by_cases e : l = b
    · subst l
      exact ⟨d,fun _ => rfl,stays.symm ▸ v,fun h => (h rfl).elim⟩
    have a₀ := current u start stop here stays e
    have n := (Fold.pale a₀.1 a₀.2).2.2
    rw [gate_eq u start stop here stays e] at n
    have w : l.val ∈ z.boss ⁻¹' T := by
      change z.boss l.val ∈ T
      rw [show z.boss l.val = k from l.prop]
      apply u.member (room start stop here)
      rw [here]; exact Fold.wide start stop.le
    obtain ⟨D,d,v⟩ := Calendar.short r u.calendar
      (Calendar.lower u.data u.calendar u.safe) u.outer u.next w (u.enters (room start stop here) l).1 n
    exact ⟨D,fun h => (e h).elim,v,fun _ => d⟩
  choose e h₀ q a₀ using h
  exact ⟨e,h₀ _ rfl,q,a₀⟩

end Shift
end Pale
end NR15.Flag.Ordered


