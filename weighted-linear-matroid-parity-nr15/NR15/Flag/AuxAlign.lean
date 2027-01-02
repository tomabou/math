import NR15.Flag.AuxClone

/-! The full colour and price metadata follow from agreement
on the corresponding physical regions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree NR15.Flag.Ordered
open NR15.Root NR53.Phys.Bands
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i j : Fin N}
  {K : Type} {τ : Reprice.Task K N}
  {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
  {Y : Publication F N L}
  {x : Cabinet F} {g : ℕ} {a : Node N}

variable {M : ℕ} {σ : Fin N → Fin M}
  {p' s' : Fin M → ℤ} {h' : Fin M → Pile F}
  {U' H' : Type} {D' : Skew.Family F (Fin M) U'} {R' : Hubs D' H'}
  {P' : H' → FamilyOut F (Fin M)}
  {L' : Type} [DecidableEq L']
  {z' : Layer R' p' s' h' P'} {q' : z'.Tops → Tagged F (Fin M) L'}
  {k' : H'} {T' : Set H'} {i' j' : Fin M}
  {K' : Type} {τ' : Reprice.Task K' M}
  {A' : Matrix (Fin M) (Fin M) F} {f' : L' → K'} {pay' : L' → ℤ}
  {Y' : Publication F M L'}
  {y : Cabinet F} {g' : ℕ} {b : Node M}

open NR15.Flag.Ordered.TF
variable [Fintype L] [Fintype L'] [DecidableEq F]
    {d : ↥(NR15.Flag.Ordered.TF.Children z k) → Ledger F N L}
    {d' : ↥(NR15.Flag.Ordered.TF.Children z' k') → Ledger F M L'}
    {e : Cells d ≃ Cells d'}



variable {I : ↥(NR15.Flag.Ordered.TF.Children z k) ≃ ↥(NR15.Flag.Ordered.TF.Children z' k')}
    (same : ∀ i, Cloned σ (d i) (d' (I i)))
    (good : ∀ i, (d i).Valid (q i.val) (z.hubs.hub i.val) (Drain.before R p h) s)
    (good' : ∀ i, (d' i).Valid (q' i.val) (z'.hubs.hub i.val) (Drain.before R' p' h') s')

include good in
theorem has_entry (i : Cells d) : ∃ j, coords d i j ≠ 0 := by
  apply Function.ne_iff.mp
  rcases i with ⟨i,_|j⟩
  · intro t
    have e := congrFun t (z.hubs.hub i.val)
    change axis F _ _ = (0:F) at e
    simp [axis] at e
  exact Ledger.Valid.nonzero (R:=z.hubs) (Q:=q) (good i) j

include same good good' in
theorem alignment (heads : ∀ i, z'.hubs.hub (I i).val = σ (z.hubs.hub i.val))
    (sides : ∀ i, coords d i ∈ zone F (grove R k))
    (inj : Set.InjOn σ (grove R k))
    (shade : ∀ i ∈ grove R k, s' (σ i) = s i)
    (cost : ∀ i ∈ grove R k, Drain.before R' p' h' (σ i) = Drain.before R p h i) :
    Replay d d' (reindex same) σ := by
  have a := congruent same heads
  have exec (i : Cells d) :
      ∃ j ∈ grove R k, coords d i j ≠ 0 ∧ coords d' (reindex same i) (σ j) ≠ 0 := by
    obtain ⟨j,g⟩ := has_entry good i
    have e := zone_iff.mp (sides i) _ g
    exact ⟨j,e,g,by rw [a.places,send_at inj (sides i) e];exact g⟩
  refine ⟨a,?_,?_,order_reindex same⟩
  · intro i
    obtain ⟨j,m,v,w⟩ := exec i
    rw [← colors good' _ _ w,shade _ m,colors good _ _ v]
  intro i
  obtain ⟨j,m,v,w⟩ := exec i
  rw [← rates good' _ _ w,cost _ m,rates good _ _ v]

end NR15.Flag.Aux
