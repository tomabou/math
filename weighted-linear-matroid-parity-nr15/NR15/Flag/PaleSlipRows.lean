import NR15.Flag.PaleSlipData

/-! The three contiguous row numbers implement a satellite's five
readings; two are direct trials on its own physical axes. -/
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


theorem lineZero (t : Ticket F) (l : ℕ) :
    query t (3*l) = trialRow t l := by
  funext i
  simp only [query,show 3*l%3=0 by omega,show 3*l/3=l by omega,if_true]

theorem lineOne (t : Ticket F) (l : ℕ) :
    query t (3*l+1) = fun i => Probe.pairAt t.1.1 (step t l-1) i (left t l) := by
  funext i
  simp [query,show (3*l+1)%3=1 by omega,show (3*l+1)/3=l by omega]

theorem lineTwo (t : Ticket F) (l : ℕ) :
    query t (3*l+2) = fun i => Probe.pairAt t.1.1 (step t l-1) i (right t l) := by
  funext i
  simp [query,show (3*l+2)%3=2 by omega,show (3*l+2)/3=l by omega]

include ticket r st base q₀ in
theorem reads (a₀ : Layout r.sound a I) :
    Readings M r.sound a I (plan X) d₀ := by
  intro j i w l t
  have c : X.1.2.2.1 = I.1 := length r ticket
  have v : total X.1 = 3*I.1 := by rw [total,c]
  have y := available r ticket st base q₀ (j₀:=3*j.val) (by omega) l t
  have u := available r ticket st base q₀ (j₀:=3*j.val+1) (by omega) l t
  have m := available r ticket st base q₀ (j₀:=3*j.val+2) (by omega) l t
  obtain ⟨e,b,_,g⟩ := pair r ticket j i w a₀
  rw [lineZero,trialRow,pivot r ticket,g,own r ticket] at y
  rw [lineOne,e,g,own r ticket] at u
  rw [lineTwo,b,g,own r ticket] at m
  rw [row (by rw [c];exact j.isLt)]
  exact ⟨y,u,m⟩

end Slip
end Pale
end NR15.Flag.Ordered

