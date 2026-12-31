import NR53.DrainSource
import NR53.RivalForest
import NR53.ThinSend

/-! Read the equality graph directly from a rearmed numerical state. The marker gates require no further time advance. -/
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

section
local notation "rc" => (Sum.inl : Fin p → Name p S)

section

def solver (z : Depot F) := litData (start z 0).1.1

namespace Chart
variable (c : Chart A w J S L z R P f m g)
include c
local notation "B" => startHubs R (Prod.fst (Prod.fst (start z 0)))

theorem rested (b : Feasible A w L J S) :
    Portals R (start z 0) P f m := by
  have e : Ordinary.shift L 0 = L := by simp [Ordinary.shift]
  have a : Chart A w J S (Ordinary.shift L 0) z R P f m g := by rwa [e]
  exact a.portals b

theorem posted (b : Feasible A w L J S) :
    EndGraph B (solver z) f m ∧ Function.Injective (B).tip ∧
    ∀ T, T ⊆ S → (acceptsSet B f (axes m g T) ↔ ∃ K, Tight A w L J S K T) := by
  have d := c.rested b
  refine ⟨d.graph,c.bij,fun T t => ?_⟩
  rw [← d.reached rfl]
  apply c.meaning.attainable c.pins _ t
  intro i
  change z.1.1.2 (m (g i)).val - (0:ℤ) = _
  rw [sub_zero,c.value]

end Chart

end

/-! A grouped recovery result identifies an actual tight exchange at the original pair numbers. Both support and price identities use the same label set. -/
namespace Source
variable (q : Source A w J S τ C s z) (c : Chart A w J S L z R P f m g)

include q c

theorem scope (V : Selection p) (T : Selection r) :
    Drain.scope τ rc V (axes m g T) = (layout τ).domain V T := by
  ext i
  change (i ∈ axes m g T ∨ ∃ k ∈ V, τ.name i = rc k) ↔ i ∈ (layout τ).used V T
  rw [member,Layout.used,List.mem_append,Layout.real,Layout.single]
  simp only [(q.filed.named c _).1,layout]
  conv => rhs; rw [or_comm]
  apply or_congr Iff.rfl
  refine exists_congr fun k => and_congr_right (fun _ => ?_)
  constructor
  · intro e
    rcases τ.pairs i e with v|v
    · exact ⟨false,v⟩
    · exact ⟨true,v⟩
  · rintro ⟨b,rfl⟩
    simp [Reprice.Task.name]

omit q in
theorem unit_fee (T : Selection r) :
    -(∑ i ∈ axes m g T, (evalAt n z.1.1.2) i) = 2*cost L.price (S \ T) := by
  have e := c.pins.owed_at (y:=(start z 0).1.1) (L:=L)
    (fun i => by change z.1.1.2 (m (g i)).val - (0:ℤ) = _;rw [sub_zero,c.value]) T
  change -(∑ i ∈ axes m g T, (evalAt n z.1.1.2 i - (0:ℤ))) = _ at e
  simpa only [sub_zero] using e

end Source

/-! The first coordinate of a real pair never belongs to a temporary
singleton part, including after crossing an arbitrary number of marks. -/
section
open Recovery.Extract
namespace Source
variable (q : Source A w J S τ C s z) (c : Chart A w J S L z R P f m g)

section

include q c
local notation "R₀" => startHubs R (Prod.fst (Prod.fst (start z 0)))

theorem not_private (j : Fin p) : Drain.pos R τ rc j ∈ others R f := by
  intro v
  obtain ⟨x,t,h⟩ := protected_of_home c.aux.single (τ.fst (rc j)) v
  obtain ⟨i,rfl⟩ := c.pins.all _ t
  have e := q.filed.named c i
  have y : τ.name (τ.fst (rc j)) = .inr i := by
    rcases h with h|h
    · rw [h,e.2,τ.right]
    · rw [h,e.1,τ.left]
  rw [τ.left] at y
  contradiction

theorem real_minor (h : Tight A w L J S K T) {Y : Set H}
    (l : ∀ j ∈ J ∆ K, Drain.pos R τ rc j ∈ Y) :
    payable P (others R f ∩ Y) (matrixForm D.form) (axes m g T)
      (-(∑ i ∈ axes m g T, evalAt n z.1.1.2 i)) := by
  have z₀ : (∑ i ∈ J ∆ K, pairFee J w i) =
      -(∑ i ∈ axes m g T, evalAt n z.1.1.2 i) := by
    have t := h.exactCost
    rw [slack_formula h.sub] at t
    rw [fee_sum,symmDiff_symmDiff_cancel_left,unit_fee c]
    omega
  rw [← z₀]
  apply ((q.raw c).limited Set.inter_subset_left).realize (q.flat c T)
    _ (fun j u => ⟨q.not_private c j,l j u⟩)
  · rw [q.scope c,q.base.test _ _ h.sub,symmDiff_symmDiff_cancel_left]
    exact h.basis
  · intro i v j _ e
    obtain ⟨i,_,rfl⟩ := member.mp v
    rw [(q.filed.named c i).1,τ.left] at e
    contradiction

end

/-! A surviving numerical chart therefore satisfies localization for *all*
tight competitors, with the actual physical position as the label. -/
section

include q c
local notation "R₀" => startHubs R (Prod.fst (Prod.fst (start z 0)))

theorem locate :
    ∃ lab : Fin p → Fin n, Function.Injective lab ∧
      ∀ K T, Tight A w L J S K T → ∀ Y : Set H,
        (∀ j ∈ J ∆ K, (R₀).ofAxis (lab j) ∈ Y) →
        ∃ v, Mix (virtuals R₀) (others R₀ f ∩ Y) v ∧
          testAxes (matrixForm (trimmed D z.1.1.2).form)
            (removed (fun i => m (g i)) T) v ≠ 0 := by
  refine ⟨fun j => τ.fst (rc j),?_,?_⟩
  · intro i j e
    have z := congrArg τ.name e
    rw [τ.left,τ.left] at z
    exact Sum.inl.inj z
  intro K T h Y u
  have a := c.stack.saved.shape paint_odd
  have t : Skew.Hubs.Shape R₀ (evalAt n z.1.1.2) (Front.paint n (start z 0).1.1) P :=
    ⟨a.real,a.place⟩
  exact (zero_grade (S:=others R₀ f ∩ Y) t c.stack.root.priced).mp (q.real_minor c h u)

end

/-! Equivalent ordinary instances at a terminal chart with an arbitrary old forest. A recovered label set simultaneously tests the desired units and realizes the original tight equality. -/
section

include q c
local notation "R₀" => startHubs R (Prod.fst (Prod.fst (start z 0)))

omit q in
theorem singles (i : Fin n) :
    (∃ k : ↥S, m (g k) = i) ↔ ∃ k, f k ∧ m k = i := by
  refine ⟨fun ⟨k,e⟩ => ⟨_,c.pins.marked k,e⟩,?_⟩
  rintro ⟨k,u,rfl⟩
  obtain ⟨j,rfl⟩ := c.pins.all k u
  exact ⟨j,rfl⟩

end

end Source
end

end

/-! The same compact ordinary solver can be used after a motion with old active branches. Its tag hypothesis is separate from the algebraic and size invariants. -/
section
open Packing
universe u
variable {l : Answer}
local notation "R₀" => startHubs R (Prod.fst (Prod.fst (start z 0)))

theorem Masks.sel (e : Masks l J S) :
    J = Substitute.Pool.chosen p l.1 ∧ S = Substitute.Pool.chosen r l.2 := by
  constructor <;> ext i <;> simp [Substitute.Pool.chosen,e.pair,e.one]

end

end NR53.Branched
