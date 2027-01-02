import NR15.Flag.PaleFilled

/-! Every satellite belongs to a real pair, including in a
calendar that also contains auxiliary pairs. -/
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


include r calendar grows

theorem present (w : IndexStack.wide j (Level.cell x g j)) (l : i ∈ Level.cell x g j) :
    Fold.Panel.serial M i.val < m := by
  have room := grows _ (Nat.zero_le _) _ w
  obtain ⟨U,H,hU,D,R,p,h,P,T,z,q,u⟩ :=
    calendar g (Nat.zero_le _) ⟨_,room⟩
  have h₁ := u.slice.identifies l
  have owner : R.ofAxis i ∈ T := u.member (by rw [h₁];exact room) (by rw [h₁];exact w)
  obtain ⟨k,h⟩ := u.data.real _ owner
  exact (r.serial i k h).trans_lt k.isLt

include z₀ v in
theorem entries (t : ℕ) (l : t < Batch.pairs V) :
    (Batch.row V t).2.1.2.2 = (src t).val := by
  rw [v.amount] at l
  obtain ⟨i,z,c⟩ := z₀.hit ⟨t,l⟩
  have b := v.data ⟨t,l⟩ i c
  have e := present r calendar grows (Fold.wide le_rfl (Fold.depth b₀ a))
    (Fold.in_body.mp (mem_sdiff.mp z.1).1)
  exact (congrArg (fun a : ℕ × ℕ × ℕ => a.2.2) b.1).trans (b.2.2.2.2 e)

end Pale
end NR15.Flag.Ordered

