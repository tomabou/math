import Rank2.Internal.PlainStep
import Rank2.Internal.BagExtract

/-! Coordinate-free statement of the representative exchange:
permutations of the sites within one split class do not alter the
induced graph. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack
open Rank2.Prime (Edge H gap clean Silent)
open Pulse (Rigid)
open Bag (Live)
open Transfer Pencil Bundle
variable {m n : ℕ} {K : Type} [Field K]
    {a : Left m K} {b : Right m K} {C : Mid m K}
    {W : Cells m K} {f : Fin m → Fin m} {σ τ : Fin n → Fin m}
    {i j k : Fin n} {x y z r u t v l : Fin m}

def view (W : Cells m K) (σ : Fin n → Fin m) : Cells n K :=
  fun i j => W (σ i) (σ j)

theorem view_graph (W : Cells m K) (σ : Fin n → Fin m) :
    Edge (view W σ) = Bag.induce (Edge W) σ := rfl

theorem view_normal (a : Left m K) (C : Mid m K) (b : Right m K) (σ : Fin n → Fin m) :
    view (Rect.normal a C b) σ = Rect.normal (subL σ a) (subB σ C) (subR σ b) := rfl

theorem sub_vanish (hv : Vanishes a C b (Support.all m) 0) (σ : Fin n → Fin m) :
    Vanishes (subL σ a) (subB σ C) (subR σ b) (Support.all n) 0 := by
  apply vanishes_of_test
  intro L _ f z _ S hr
  by_contra h
  have he : Witness (subL σ (a.map f)) (subB σ (C.map f)) (subR σ (b.map f)) z :=
    ⟨hr.regular,by change (subL σ a).map f * res ((subB σ C).map f) _ *
      (subR σ b).map f ≠ 0; rw [hr.res_eq]; exact h⟩
  exact ((witness_iff σ z).mpr he).2 (hv.test f _ (Plain.global _) (of_regular
    ((witness_iff σ z).mpr he).1))

theorem sub_silent (hv : Vanishes a C b (Support.all m) 0)
    (ha : Active a b (Support.all m)) (σ : Fin n → Fin m) :
    Silent (clean (view (Rect.normal a C b) σ)) (Support.all n) := by
  rw [view_normal]
  exact Rank2.Prime.silent (Cut.sub_local σ hv.local_conditions) (Cut.sub_active σ ha) (sub_vanish hv σ)

structure Frame (W : Cells m K) (f : Fin m → Fin m) (σ : Fin n → Fin m) : Prop where
  graph : Bag.Graph (Edge W)
  part : Bag.Partition (Edge W) f
  slots : Cut.Slots (Bag.heads f) σ
  prime : Naji.Prime (Edge (view W σ))

def replace (f : Fin m → Fin m) (σ : Fin n → Fin m) (x : Fin m) :=
  fun i => if f (σ i) = f x then x else σ i

theorem alt (x : Fin m) (i : Fin n) : f (replace f σ x i) = f (σ i) := by
  unfold replace
  split <;> simp_all

theorem self (h : f (σ i) = f x) : replace f σ x i = x := ite_eq_left h
theorem away (h : f (σ i) ≠ f x) : replace f σ x i = σ i := ite_eq_right h

theorem graph_of_replacement (p : Bag.Partition (Edge W) f) (g : Bag.Graph (Edge W))
    (q : Bag.Rep (Edge W) f σ) (h : Live (Edge W) f x) :
    Bag.Rep (Edge W) f (replace f σ x) ∧ Edge (view W (replace f σ x)) = Edge (view W σ) := by
  have r : Bag.Rep (Edge W) f (replace f σ x) := by
    refine ⟨?_,?_,?_⟩
    · intro i j e
      simp only [Function.comp_apply,alt] at e
      exact q.inj e
    · intro y; obtain ⟨i,hi⟩ := q.cover y; exact ⟨i,(alt x _).trans hi⟩
    · intro i; unfold replace
      split
      · exact h
      exact q.ready i
  refine ⟨r,?_⟩
  ext i j
  by_cases e : i = j
  · subst j; exact iff_of_false (g.irref _) (g.irref _)
  have t : f (replace f σ x i) ≠ f (replace f σ x j) := fun e' => e (r.inj e')
  exact (p.both g (alt x i) (alt x j) t (q.ready i) (q.ready j)).trans
    (by simp [r.ready]; rfl)

theorem swap (p : Bag.Partition (Edge W) f) (g : Bag.Graph (Edge W))
    (q : Bag.Rep (Edge W) f σ) (h : Live (Edge W) f x)
    (hw : Rigid (clean (view W σ)))
    (hz : Silent (clean (view W (replace f σ x))) (Support.all n)) :
    Exchange.Raw (view W σ) (view W (replace f σ x)) (q.at x) := by
  refine ⟨hw,hz,(graph_of_replacement p g q h).2,?_⟩
  intro i j hi hj
  have ei : f (σ i) ≠ f x := fun e => hi (q.inj (e.trans (q.value _).symm))
  have ej : f (σ j) ≠ f x := fun e => hj (q.inj (e.trans (q.value _).symm))
  rw [view,view,away ei,away ej]

namespace Frame
variable (h : Frame W f σ)
include h

theorem rep : Bag.Rep (Edge W) f σ := h.part.rep h.slots.inj h.slots.covers

theorem fix (i) : f (σ i) = σ i := show σ i ∈ Bag.heads f by
  rw [←h.slots.covers]; exact ⟨i,trivial,rfl⟩

theorem val (x) : σ (h.rep.at x) = f x := (h.fix _).symm.trans (h.rep.value x)

theorem live (x) : Live (Edge W) f (f x) := h.part.live x

theorem vertex (hn : f x = x) : σ (h.rep.at x) = x := (h.val x).trans hn

theorem size : 5 ≤ n := by simpa using h.prime.large

theorem between (e : f x ≠ f y) :
    Edge W x y ↔ Live (Edge W) f x ∧ Live (Edge W) f y ∧ Edge W (f x) (f y) :=
  h.part.both h.graph (h.part.stable x).symm (h.part.stable y).symm e (h.live _) (h.live _)

theorem pivot (t : Fin m) : ∃ x, f x = x ∧ Edge W x (f t) := by
  obtain ⟨j,e⟩ := h.prime.has (h.rep.at t)
  refine ⟨σ j,h.fix _,?_⟩
  rw [←h.val]
  exact h.prime.symm e

theorem other (e : f u ≠ f t) : ∃ x, f x = x ∧ Edge W x (f t) ∧ x ≠ f u := by
  obtain ⟨j,_,hj,hj'⟩ := h.prime.other (h.rep.at t) (h.rep.at u) (mt (h.rep.eq _ _).mp e.symm)
  refine ⟨σ j,h.fix _,?_,?_⟩
  · rw [←h.val]; exact h.prime.symm hj'
  rw [←h.val]
  exact h.slots.inj.ne hj

end Frame
end Rank2.Internal.Sack
