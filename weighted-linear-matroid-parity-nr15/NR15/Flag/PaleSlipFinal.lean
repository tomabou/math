import NR15.Flag.PaleSlipRows
import NR15.Flag.PaleSlipPay
import NR15.Flag.SlotBounds

/-! An entire pale pass, with the time certificate charged to
the size of the core and to one black sweep per pair. -/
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

namespace Slip
variable {X : ArrayIn F} {j₀ : ℕ}
  (ticket : X.1 = (M,a.val,I))
  (st : Bundle.Stores d₀ X.2.1.1)
  (base : ∀ i : Fin d₀.n, Bundle.name X.2.1.1 i.val < X.2.1.2)
  (q₀ : Pays X d₀)

variable (a₀ : Layout r.sound a I)
    (h₀ : AtCell x y s (Fold.bot a) (Fold.hub r.sound a) d₀)
    (white : ∀ i : Fin N, Level.count x ≤ i.val → s i = -1)
    (binary : ∀ i, s i = 1 ∨ s i = -1)
    (calendar : Begins x A τ f pay s y 0)
    (grows : Growing N x 0)


include ticket r st a₀ h₀ white

theorem usage : Batch.tally (plan X) ≤ #(Fold.Core r.sound a) +
    2*I.1 + I.1*(#(Fold.black x (Fold.Core r.sound a))+1) := by
  have c : Batch.pairs (plan X) = I.1 := length r ticket
  have sub : ∀ j, j ∈ Level.cell x (Fold.bot a) (Fold.hub r.sound a) →
      j ∈ Fold.Core r.sound a := fun _ q => Fold.in_core.mpr q
  have q : Counter.width (Batch.handle (plan X)) = d₀.n + 1 :=
    congrArg (· + 1) st.len
  rw [Batch.tally,q,Batch.width,c]
  exact Nat.add_le_add (Nat.add_le_add_right (h₀.width sub) _)
    (Nat.mul_le_mul_left _ (h₀.marked white sub st))

include base q₀ binary calendar grows in
theorem ready :
    ∃ (D : Ledger F N (Fin m)) (src : ℕ → Fin m),
      AtCell x y s (Fold.top a) (Fold.hub r.sound a) D ∧
      Batch.Shape d₀ D (plan X) src ∧
      ∀ i < Batch.pairs (plan X), (Batch.row (plan X) i).2.1.2.2 = (src i).val := by
  have y := present r calendar grows (Fold.wide le_rfl (Fold.depth r.sound a))
    (Fold.in_body.mp (Fold.home r.sound _))
  let b : Fin m := ⟨_,y⟩
  let e := fun j => Fold.Panel.serial M (I.2 j)
  let src := fun j => if w : e j < m then (⟨_,w⟩ : Fin m) else b
  have c : Filled M r.sound a I (plan X) src := full r ticket a₀
    (fun j w => by rw [show src j = ⟨_,w⟩ from dif_pos w])
  have g := reads r ticket st base q₀ a₀
  obtain ⟨D,p,s⟩ := completeSlot r a₀ c h₀ g st white binary calendar grows
  exact ⟨D,src,p,s,entries r a₀ c calendar grows⟩

end Slip
end Pale
end NR15.Flag.Ordered

