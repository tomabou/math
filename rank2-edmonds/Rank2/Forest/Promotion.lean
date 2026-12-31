import Rank2.Forest.Stored
import Rank2.Forest.LineScan

/-!
# Resetting an epoch without changing the projection
At a dense boundary every exterior component is checked for rank
two. Such a component can be permanently excluded at no change to
its selected flag, any pivot, or the accounting potential.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Memory
open Internal Circuit
open scoped Classical

variable {m p : ℕ} {K : Type} [Field K] {Y : Memory m p}
    {C : Mid m K} {R : EntryTable m p K} {v : Probe p K}

abbrev Change (Y : Memory m p) :=
  ∀ i, Option (Seal (Y.forest.set i) (Fin p))

def Preserves (c : Y.Change) :=
  ∀ i, Y.forest.selected i = true → c i = none

def replacement (c : Y.Change) (i : Y.nodes) :=
  (c i).elim (Y.stamp i) Stamp.inner

def promote (c : Y.Change) (hc : Preserves c) : Memory m p where
  nodes := Y.nodes
  finite := Y.finite
  forest := Y.forest
  cover := Y.cover
  frozen := Y.frozen
  stamp := replacement c
  free := by
    intro i
    unfold replacement
    cases he : c i with
    | none => exact Y.free i
    | some s =>
      refine iff_of_false ?_ (by simp)
      intro hi
      rw [hc i hi] at he
      contradiction
  inside := Y.inside
  held := by
    intro i j hi hj
    obtain ⟨s,hs⟩ := Y.held i j hi hj
    unfold replacement
    cases he : c i with
    | none => exact ⟨s,hs⟩
    | some t => exact ⟨t,rfl⟩

def Check (Y : Memory m p) (C : Mid m K) (R : EntryTable m p K) (v : Probe p K)
    (i : Y.nodes) : Option (Seal (Y.forest.set i) (Fin p)) → Prop
  | none => OnLine (Y.forest.set i) (R*v) (actual R)
  | some s => Y.forest.selected i = false ∧
    Stamp.Valid (D := Y.forest.active) C R (.inner s)

variable {c : Y.Change}

theorem preserves (he : ∀ i, Y.Check C R v i (c i)) : Preserves c := by
  intro i hi
  have hh := he i
  cases hc : c i
  · rfl
  · rw [hc,Check,hi] at hh
    exact (Bool.noConfusion hh.1)

theorem promoted (hy : Y.Prepared C R v) (hz : Y.Canonical (R*v))
    (he : ∀ i, Y.Check C R v i (c i)) :
    (promote c (preserves he)).Original C R v := by
  refine ⟨⟨⟨hy.kept.live,hy.kept.edges,?_⟩,hy.valid,?_,hy.screen,hy.blocked⟩,hz,?_⟩
  · intro i
    change Stamp.Valid C R (replacement c i)
    have hh := he i
    unfold replacement
    cases hc : c i
    · exact hy.kept.kept i
    · rw [hc] at hh
      exact hh.2
  · intro i
    change (replacement c i).OneWay C (R*v)
    unfold replacement
    cases hc : c i
    · exact hy.oneWay i
    · exact trivial
  · intro i hi
    change (replacement c i).locked = false at hi
    have hh := he i
    unfold replacement at hi
    cases hc : c i
    · rw [hc] at hh
      exact hh
    · rw [hc] at hi
      contradiction

theorem potential_promote (hc : Preserves c) : (promote c hc).potential = Y.potential := rfl

end Rank2.Forest.Memory
