import NR15.Flag.PaleAvailable

/-! Decode the fields laid out by the common scan. -/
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

include ticket r

theorem length : (plan X).1.2.1 = I.1 := congrArg (fun t : Ticket F => t.2.2.1) ticket

theorem salary : wage X.1 = Slice.wage x := by
  funext j i
  rw [ticket,wage]
  change Slice.wage (Fold.Panel.cabinet M) j i = _
  rw [r.same,Fold.thin_wage]

theorem depths :
    firstDepth X.1 = Fold.top a ∧ lastDepth X.1 = Fold.bot a := by
  rw [ticket,firstDepth,lastDepth,r.valid.dir]
  exact ⟨rfl,rfl⟩

theorem pair (l : Fin I.1) (i : Fin N) (w : I.2 l.val = i.val)
    (a₀ : Layout r.sound a I) :
    left X.1 l.val = i.val ∧ right X.1 l.val = Fold.Panel.peer M i.val ∧
    token X.1 l.val = Fold.Panel.serial M i.val ∧
    step X.1 l.val = Fold.gate r.sound a i := by
  have v := (a₀.spec l).1.1
  rw [show a₀.pin l = i from Fin.ext (((a₀.spec l).2).symm.trans w)] at v
  rw [ticket]
  simp only [right,token,step,left,w]
  exact ⟨trivial,trivial,trivial,(r.more a).exitAt i v⟩

theorem own : X.1.1 = M := congrArg Prod.fst ticket

theorem full (a₀ : Layout r.sound a I)
    (tag : ∀ j, Fold.Panel.serial M (I.2 j) < m →
      Fold.Panel.serial M (I.2 j) = (src j).val) :
    Filled M r.sound a I (plan X) src := by
  have c : X.1.2.2.1 = I.1 := length r ticket
  obtain ⟨t,b⟩ := depths r ticket
  have k := pivot r ticket
  refine ⟨c,?_,?_,?_⟩
  · change wage X.1 (lastDepth X.1) (head X.1) = _
    rw [salary r ticket,b,k];rfl
  · change wage X.1 (firstDepth X.1) (head X.1) = _
    rw [salary r ticket,t,k];rfl
  intro j i w
  obtain ⟨e,u,l,g⟩ := pair r ticket j i w a₀
  have m := tag j.val
  rw [w] at m
  rw [row (by rw [c];exact j.isLt)]
  simp only [item,prices,trialRow,e,u,l,g,salary r ticket,k,own r ticket]
  exact ⟨trivial,trivial,trivial,trivial,m⟩

end Slip
end Pale
end NR15.Flag.Ordered

