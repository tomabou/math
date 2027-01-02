import NR15.Flag.PalePushLayer

/-! Fold all consecutive white-only layers with a retained pivot. -/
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

variable (calendar : Begins x A τ f pay s y 0)
    (grows : Growing N x 0)


include r calendar grows z₀ v h₀ seen st white binary

theorem fromBottom (g : ℕ) (start : Fold.top a ≤ g) (b : g ≤ Fold.bot a) :
    ∃ d : Ledger F N (Fin m), AtCell x y s g (Fold.hub b₀ a) d ∧
      Installed d₀ d V src (z₀.cut g) (I.1-z₀.cut g) (wageOn N x g (Fold.hub b₀ a)) := by
  induction b using Nat.decreasingInduction with
  | self =>
    refine ⟨d₀,h₀,?_⟩
    rw [z₀.seed,Nat.sub_self,← v.amount,← v.base]
    exact seeds _ _ _
  | of_succ g h p =>
    have w : IndexStack.wide (Fold.hub b₀ a) (Level.cell x g (Fold.hub b₀ a)) :=
      Fold.wide start (Nat.le_of_succ_le h)
    obtain ⟨U,H,hU,D,R,p₀,h₁,P,T,z,q,u⟩ :=
      calendar g (Nat.zero_le _) ⟨_,grows g (Nat.zero_le _) _ w⟩
    letI := hU
    have k := u.same (Fold.resident b₀ w)
    obtain ⟨b₁,e⟩ := Shift.unique u start h k
    obtain ⟨d,t,a₀⟩ := p (Nat.le_succ_of_le start)
    rw [← k] at t a₀
    rw [← k]
    exact Shift.push r u start h k e z₀ v h₀ seen st white binary t a₀

theorem completeSlot :
    ∃ d : Ledger F N (Fin m), AtCell x y s (Fold.top a) (Fold.hub b₀ a) d ∧
      Batch.Shape d₀ d V src := by
  obtain ⟨d,h,t⟩ := fromBottom r z₀ v h₀ seen st white binary calendar grows
    (Fold.top a) le_rfl (Fold.depth b₀ _)
  rw [z₀.final,Nat.sub_zero,← v.amount,← v.finish] at t
  exact ⟨d,h,t.complete⟩

end Pale
end NR15.Flag.Ordered

