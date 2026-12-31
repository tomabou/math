import NR53.FlipMovePay
import NR53.DrainAll

/-! The physical history returned by the numerical search satisfies the tagging theorem, including original signed pair fees and singleton addresses. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
open Finset Matrix Skew Skew.Hubs Wedge Front
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {d : Mem ℕ} {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}
variable [DecidableEq F] {z : Depot F} {live : Mem Bool}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
open scoped symmDiff
variable {V Y : Selection p} {Z : Selection r} {x : Fin n}
variable {a : Layout p S n} {π : Fin n → ℤ}
open Wedge.Recover Ordinary
variable {Q : H → Tagged F (Fin n) (Fin p)}
  {y : Recovery.Labels.Return F}
local notation "rc" => (Sum.inl : Fin p → Name p S)
namespace Source
variable (q : Source A w J S τ C s z) (c : Chart A w J S L z R P f m g)
include q c

theorem real_leaf (i : Fin n) (u : R.ofAxis i ∈ others R f) :
    ∃ j : Fin p, τ.name i = rc j := by
  have hv := q.filed.trace.physical
  rw [(printed c.stack.root.data).1] at hv
  obtain ⟨v,t⟩ := hv
  match e : τ.name i with
  | .inl k => exact ⟨k,rfl⟩
  | .inr j =>
    have r := t.covers i (g j) (by simp [Recording.label,e,(q.filed.named c j).2])
    rw [Wedge.home,Wedge.home,c.aux.head _ (c.pins.marked j)] at r
    exact ((show ¬ f (R.hub (R.ofAxis i)) from u) (r.symm ▸ c.pins.marked j)).elim

theorem raw : Drain.Data C τ rc (pairFee J w) R (evalAt n z.1.1.2) (Front.paint n (start z 0).1.1) (fun i : Fin n => z.2 i.val) P (others R f) := by
  obtain ⟨e,t,_,d⟩ := q.filed.trace
  obtain ⟨a,b⟩ := printed c.stack.root.data
  rw [a,b] at e
  refine ⟨e,c.stack.clean,c.stack.saved,t,paint_odd,Sum.inl_injective,q.real_leaf c,?_⟩
  intro j
  have m := d (.inl j) (mem_image_of_mem rc (mem_univ _))
  rw [leafPrice,a,q.signed] at m
  exact m.symm

theorem flat (T : Selection r) : ∀ i ∈ axes m g T, (z.2 i.val).2.1 = 0 := by
  intro i l
  obtain ⟨j,h,rfl⟩ := member.mp l
  exact (q.filed.trace.depth _).head.mp
    (c.flat _ ⟨_,c.pins.marked j,Or.inr rfl⟩)

end Source

end NR53.Branched
