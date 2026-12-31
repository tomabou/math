import Rank2.Forest.BfsCost
import Rank2.Forest.Plan

/-! The tie convention in the queue agrees with Graph.prev, so every
parent used by the contraction, including those on cycles, is determined
by the numeric label table. -/
set_option autoImplicit false
namespace Rank2.Forest.Bfs
open Graph
variable {m d : ℕ}

variable {f : Fin m → Ticket m} {E : Fin m → Fin m → Prop}
    {e : Cables m d} {I : Type} {F : Atlas m I} {P : Plan F}
    {r v : Fin m} {s : Scan m}

theorem Result.ranges (h : Result E f) {a b : Fin m} (he : E a b)
    (hr : first E r) (ha : (f a).root = r) : (f b).root = r :=
  (h.members r hr b).mp (((h.members r hr a).mpr ha).trans ⟨1,.single he⟩)

theorem Result.distance (h : Result E f) (hr : first E r) (hv : Reach E r v) :
    (f v).depth = dist E r v := by
  rw [h.depth,(h.members r hr v).mp hv]

theorem Result.previous (h : Result E f) (hr : first E r) (hv : Reach E r v) :
    (f v).parent = prev E r v := by
  have he := (h.members r hr v).mp hv
  by_cases hn : v = r
  · subst v
    exact (h.self _ he).trans (prev_eq ..).symm
  obtain ⟨hp,ha,hd⟩ := h.parent v (he ▸ Ne.symm hn)
  have hh := (h.members r hr _).mpr (hp.trans he)
  obtain ⟨hf,hb,ht⟩ := prev_spec hv hn
  refine le_antisymm (h.least _ _ hb ?_) (prev_le hv hn hh ha ?_)
  · rw [h.distance hr hv,h.distance hr hf,ht]
  · rw [← h.distance hr hv,← h.distance hr hh,hd]

theorem Result.area (h : Result P.link f) (w : P.Roots) (v : Fin m) :
    P.area w v = true ↔ (f v).root = w.val :=
  (mem ..).trans (h.members _ w.property.2 _)

theorem Complete.bound (h : Complete e s) (v : Fin m) :
    (s.label v).depth < m := by
  have obtainAll (n : ℕ) (a : Fin m) (ha : (s.label a).depth = n) :
      ∀ j ≤ n, ∃ u : Fin m, (s.label u).depth = j := by
    induction n generalizing a with
    | zero =>
      intro j hj
      exact ⟨a,ha.trans (Nat.eq_zero_of_le_zero hj).symm⟩
    | succ n ih =>
      intro j hj
      rcases hj.eq_or_lt with rfl|hlt
      · exact ⟨a,ha⟩
      rcases (h.valid a).via with ⟨hx,_⟩|⟨_,_,_,hp⟩
      · rw [hx] at ha
        contradiction
      · exact ih _ (Nat.succ.inj (hp.symm.trans ha)) j (Nat.lt_succ_iff.mp hlt)
  have hh (i : Fin ((s.label v).depth + 1)) :=
    obtainAll _ v rfl _ (Nat.lt_succ_iff.mp i.isLt)
  let u := fun i => (hh i).choose
  have hu : Function.Injective u := by
    intro i j hij
    exact Fin.ext (((hh i).choose_spec).symm.trans
      ((congrArg (fun t => (s.label t).depth) hij).trans (hh j).choose_spec))
  simpa using Fintype.card_le_of_injective _ hu

theorem Device.output_depth {e : Cables m (m+m)}
    (hs : ∀ u v, edge e u v → edge e v u) (v : Fin m) :
    (Device.output e v).depth < m := by
  cases m with
  | zero => exact Fin.elim0 v
  | succ => exact (complete _ hs).bound v


end Rank2.Forest.Bfs
