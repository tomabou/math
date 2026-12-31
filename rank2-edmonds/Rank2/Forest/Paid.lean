import Rank2.Forest.Contraction
import Rank2.Forest.Depth

/-!
# Payment for a completed turn

This proof applies unchanged at initialization when the ledger is
empty and old information may have come from a smaller restriction.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Draft
open Internal Charge
open scoped Classical

variable {m p k h : ℕ} {K : Type} [Field K] {Y : Memory m p}
    {J : Journal Y} {C : Mid m K} {R : EntryTable m p K} {x v u : Probe p K}
    {P : Draft J} {z : P.Report} {a : Fin m → Fin 2}

theorem account (z : P.Report) (a : Fin m → Fin 2) :
    Account Y (contract z a) P.home J.processed.card
      (∑ i ∈ J.inner, Inner.size Y.forest i) := by
  let Z := contract z a
  let f : Y.nodes → Z.nodes := P.home
  have hc : Carries Y.forest Z.forest f := carries z a
  rw [←J.count,←J.amount]
  have hh := charge_all (Y := Y) (Z := Z) (f := f) hc P.marked.assigned
    (P.marked.keep P.legal (ok z))
    (freeze_mass Y.cover J.frozen Y.clear (fun i hi =>
      P.marked.assigned i (P.marked.internal i hi).1))
  refine ⟨hc,_,num_mono ?_,num_mono ?_,hh⟩
  · intro i hi
    simp [charged,hi]
  · intro i hi
    change lost f i = true at hi
    simp [charged,hi]

theorem Accurate.activated (hp : P.Accurate C R x) (hj : J.Valid C R v u) :
    J.starts.card ≤ added Y (contract z a) := by
  change J.starts.card ≤ Fintype.card (Added Y.forest.active P.D)
  rw [Fintype.card_subtype]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨he,j,c,hn⟩ := hj.new i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,he,?_⟩
  cases hv : P.D i
  · exact (hn (hp.inactive i hv j c)).elim
  · rfl

theorem Accurate.payment (hp : P.Accurate C R x) (hj : J.Valid C R v u)
    (z : P.Report) (a : Fin m → Fin 2) : J.size ≤ drop Y (contract z a) := by
  have he := hp.activated (z := z) (a := a) hj
  have hh := (account z a).cost
  unfold Journal.size
  omega

end Rank2.Forest.Draft
