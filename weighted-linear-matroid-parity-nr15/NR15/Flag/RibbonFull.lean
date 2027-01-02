import NR15.Flag.RibbonPush

/-! A compressed batch realizes a proof-only roll and the
terminal prefix shape. -/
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

    (calendar : Walk x A τ f pay s y B E)
    (edge : Edge x (Fold.top a) (Fold.bot a) (Fold.hub b₀ a) d₀
       (Batch.seat V) W E)

include r z₀ v h₀ sent st white binary calendar edge

theorem realizeAt (g : ℕ) (start : Fold.top a ≤ g) (b : g ≤ Fold.bot a) :
    ∃ d : Ledger F N (Fin m),
      Roll M x A τ f pay s y (Fold.hub b₀ a) (Fold.bot a) d₀ g d ∧
      Installed d₀ d V src (z₀.cut g) (I.1-z₀.cut g) (wageOn N x g (Fold.hub b₀ a)) := by
  induction b using Nat.decreasingInduction with
  | self =>
    refine ⟨d₀,.ready,?_⟩
    rw [z₀.seed,Nat.sub_self,← v.amount,← v.base]
    exact seeds _ _ _
  | of_succ g h ih =>
    have t : g < Level.depth x (Fold.hub b₀ a).val :=
      (Fold.resident b₀ (Fold.wide (Nat.le_succ_of_le start) h)).1
    obtain ⟨U,H,hU,D,R,p,h₁,P,T,z,q,u,path,remote⟩ := calendar.step g ⟨_,t⟩
    have k := u.same (j:=Fold.hub b₀ a) (Fold.resident b₀ (Fold.wide start (Nat.le_of_succ_le h)))
    obtain ⟨b₁,e⟩ := Shift.unique u start h k
    obtain ⟨d,roll,a₀⟩ := ih (Nat.le_succ_of_le start)
    have f : ∀ j, d₀.column j (Fold.hub b₀ a) = 0 := fun j => h₀.valid.pack.free (some j)
    have w := Shift.all r.sound.own r.sums calendar f edge start (Nat.le_of_succ_le h)
    have t₀ := roll.check h₀
    rw [← k] at f w t₀ a₀ roll ⊢
    have lift := (Shift.lower r.sound.own r.sums u start h k e path f w).1
    obtain ⟨D,v₀,d⟩ := Shift.append r u start h k e z₀ v st white binary t₀ a₀
      sent remote lift
    exact ⟨D,.more roll v₀,d⟩

theorem realizeBatch :
    ∃ d : Ledger F N (Fin m),
      Roll M x A τ f pay s y (Fold.hub b₀ a) (Fold.bot a) d₀ (Fold.top a) d ∧
      Batch.Shape d₀ d V src := by
  obtain ⟨d,h,t⟩ := realizeAt r z₀ v h₀ st white binary sent calendar edge
    (Fold.top a) le_rfl (Fold.depth b₀ _)
  rw [z₀.final,Nat.sub_zero,← v.amount,← v.finish] at t
  exact ⟨d,h,t.complete⟩

end Pale
end NR15.Flag.Ordered

