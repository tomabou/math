import NR15.Flag.EntryPair
import NR15.Flag.RibbonAccept
/-! Each member of a white pair enters through the gate of its
mate, even when the mate is not the local hub. -/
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



variable (calendar : Begins x A τ f pay s y 0) (grows : Growing N x 0)

include r calendar grows

theorem pair_fringe (v : i ∈ Fold.Body r.sound a \ Fold.Core r.sound a) :
    ∃ j ∈ Fold.Body r.sound a \ Fold.Core r.sound a,
      Fold.Panel.peer M i.val = j.val ∧ Fold.gate r.sound a i = Fold.gate r.sound a j := by
  obtain ⟨j,p,_,e⟩ := r.peer i
  have e₀ (g : ℕ) (l : Fold.top a ≤ g) (h : g ≤ Fold.bot a) :
      g < Fold.gate r.sound a i ↔ g < Fold.gate r.sound a j := by
    rw [← Fold.gate_iff l h,← Fold.gate_iff l h]
    exact ⟨Bottom.paired_cell r calendar grows (Fold.wide l h) e,
      Bottom.paired_cell r calendar grows (Fold.wide l h) e.symm⟩
  obtain ⟨l,h⟩ := Fold.limits v
  have d := Fold.depth r.sound a
  have m := (e₀ _ le_rfl d).mp l
  have n : Fold.gate r.sound a j ≤ Fold.bot a :=
    le_of_not_gt (mt (e₀ _ d le_rfl).mpr (not_lt_of_ge h))
  refine ⟨j,mem_sdiff.mpr ⟨Fold.in_body.mpr ((Fold.gate_iff le_rfl d).mpr m),?_⟩,p,?_⟩
  · exact fun u => (not_lt_of_ge n) ((Fold.gate_iff d le_rfl).mp (Fold.in_core.mp u))
  have := e₀ _ m.le n
  have := e₀ _ l.le h
  omega

namespace Slip
variable (a₀ : Layout r.sound a I)
    {T₀ : Ticket F} (bill : T₀ = (clear M,a.val,I))

include a₀ bill
theorem arrives (h : t < T₀.2.2.1)
    {v : ℕ} (p₀ : v = left T₀ t ∨ v = right T₀ t) :
    ∃ i ∈ Fold.Body r.sound a \ Fold.Core r.sound a,
      v = i.val ∧ step T₀ t = Fold.gate r.sound a i := by
  have y₀ : t < I.1 := by rw [bill] at h;exact h
  obtain ⟨i,u,w⟩ := a₀.hit ⟨_,y₀⟩
  change I.2 t = _ at w
  have e : step T₀ t = Fold.gate r.sound a i := by
    rw [bill,step]
    change Fold.exitAt (Fold.Panel.lists M a.val) (I.2 t) = _
    rw [w]
    exact (r.more a).exitAt i u.1
  have l : left T₀ t = i.val := by rw [bill];exact w
  rcases p₀ with rfl|rfl
  · exact ⟨i,u.1,l,e⟩
  obtain ⟨j,b,k,s⟩ := pair_fringe r calendar grows u.1
  refine ⟨j,b,?_,e.trans s⟩
  rw [right,l,bill]
  exact k

end Slip
end Pale
end NR15.Flag.Ordered
