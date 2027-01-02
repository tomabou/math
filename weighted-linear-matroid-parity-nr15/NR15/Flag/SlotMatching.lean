import Mathlib.Combinatorics.Hall.Finite
import NR15.Flag.PublicView

/-! Representatives in the support of independent physical columns.
This is a dimension certificate, not a step of the program. -/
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
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}


open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} {j : Fin N}





variable {y : Publication F N L} {d : Ledger F N L}
  {q₀ : Tagged F (Fin N) L}


theorem support_injection {I : Type} [Fintype I]
    {v : I → Fin N → F} (f : LinearIndependent F v) :
    ∃ a : I → Fin N, Function.Injective a ∧ ∀ i, v i (a i) ≠ 0 := by
  let t := fun i => univ.filter (fun j => v i j ≠ 0)
  suffices ∀ s : Finset I, #s ≤ #(s.biUnion t) by
    obtain ⟨a,u,w⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp this
    exact ⟨a,u,fun i => (mem_filter.mp (w i)).2⟩
  intro s
  let E : Set (Fin N) := ↑(s.biUnion t)
  have h (i : ↥s) : v i.val ∈ zone F E :=
    zone_iff.mpr fun j g => mem_biUnion.mpr ⟨i.val,i.prop,mem_filter.mpr ⟨mem_univ _,g⟩⟩
  let a := fun i : ↥s => (⟨_,h i⟩ : zone F E)
  have q : LinearIndependent F a := by
    apply LinearIndependent.of_comp (zone F E).subtype
    exact f.comp _ Subtype.val_injective
  have r := q.fintype_card_le_finrank
  rw [Ledger.dim,Fintype.card_coe] at r
  simp only [E] at r
  refine r.trans (card_le_card ?_)
  intro i e
  simpa only [mem_filter,mem_univ,true_and,Finset.mem_coe] using e

namespace Ledger

def touch (i : Fin N) (d : Ledger F N L) := extra (axis F i) d.column

structure Matching (i : Fin N) (d : Ledger F N L) (a : d.Slot → Fin N) : Prop where
  inj : Function.Injective a
  pivot : a none = i
  nonzero : ∀ j, d.column j (a (some j)) ≠ 0

theorem Valid.matching (m : d.Valid q₀ i p s) : ∃ a, Matching i d a := by
  have t : LinearIndependent F d.column :=
    m.pack.subindep (a:=some) (fun _ _ e => Option.some.inj e) (fun _ => by simp)
  obtain ⟨a,u,v⟩ := support_injection t
  have y (j) : a j ≠ i := fun w => v j (w.symm ▸ (show d.column j i = 0 from m.pack.free (some j)))
  refine ⟨extra i a,?_,rfl,v⟩
  rintro (_|j) (_|k) e
  · rfl
  · exact (y k (Eq.symm e)).elim
  · exact (y j e).elim
  exact congrArg some (u e)

end Ledger
end NR15.Flag.Ordered

