import Rank2.Forest.Expansion
import Rank2.Forest.Forecast

/-!
# Updating the common input column
The distinguished column need only change on a strict growth of the
active set. Its height increases by at most two alphabet heights plus
a constant at each such event.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal
open scoped Classical

variable {m p n c : ℕ} {K : Type} [Field K] {Y : Memory m p}
    {E : Support m} {R : EntryTable m p K} {e : Fin n → Fin p}
    {v : Probe p K} {g : Gauge K} {C : Mid m K}
    {L : Expansion m p} {w : Fin n → K} {y : K}

theorem Space.insert_val (he : Function.Injective e) (w : Probe n K) (i : Fin p) :
    insert e w i () = if h : ∃ j, e j = i then w h.choose () else 0 := by
  rw [Space.insert,Matrix.mul_apply]
  simp only [Matrix.submatrix_apply,id_eq,Matrix.one_apply]
  split
  · next h =>
    rw [Finset.sum_eq_single h.choose]
    · simp [h.choose_spec]
    · intro j _ hj
      have hn : i ≠ e j := fun hi => hj (he (hi.symm.trans h.choose_spec.symm))
      simp [hn]
    · simp
  · next h =>
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [show i ≠ e j from fun hh => h ⟨j,hh.symm⟩]

theorem Space.insert_small (he : Function.Injective e) (hw : Stage.Bounded g c w) :
    Small g (c+2) (insert e (vector w)) := by
  intro i j
  cases j
  rw [insert_val he]
  split
  · exact (hw _).trans (Nat.le_add_right _ _)
  · exact (height_zero _).trans (by omega)

theorem strict_count (he : Inside E L.region) (hn : E ≠ L.region) :
    count E < count L.region := by
  have ha : ∃ i, E i = false ∧ L.region i = true := by
    by_contra! hh
    apply hn
    funext i
    cases hi : E i
    · exact (Bool.eq_false_iff.mpr (hh i hi)).symm
    · exact (he i hi).symm
  obtain ⟨i,hi⟩ := ha
  rw [Charge.active_change he]
  have hp := Fintype.card_pos_iff.mpr (show Nonempty (Charge.Added E L.region) from
    ⟨⟨i,hi⟩⟩)
  omega

namespace Expansion

def allowance (L : Expansion m p) (c : ℕ) := (count L.region+1)*(2*c+7)

structure Renewal (Y : Memory m p) (L : Expansion m p) (g : Gauge K) (c : ℕ)
    (C : Mid m K) (R : EntryTable m p K) (v : Probe p K) : Prop where
  live : Live L.region (R*v)
  old : ∀ i, (Y.forest.tree i).Oriented C (R*v)
  bound : Small g (L.allowance c) v

theorem unchanged (hy : Y.Compatible C R v) (hv : Small g (Y.allowance c) v)
    (hl : Y.forest.active = L.region) : Renewal Y L g c C R v := by
  refine ⟨by rw [←hl]; exact hy.live,hy.edges,?_⟩
  rw [allowance,←hl]
  exact hv

theorem renewal (hy : Y.Compatible C R v) (hv : Small g (Y.allowance c) v)
    (hl : Correct R L) (hn : Y.forest.active ≠ L.region)
    (he : Function.Injective e) (hp : Panel Y.forest.active R e)
    (hw : Stage.Bounded g c w) (hs : Hits (R.submatrix id e) (vector w))
    (hy' : height g y ≤ c)
    (hg : Activation.Sweep Y.cover.parent C (R*v) (R.submatrix id e * vector w) y) :
    Renewal Y L g c C R (v + y • Space.insert e (vector w)) := by
  refine ⟨hl.live ?_,?_,?_⟩
  · intro i hi
    rw [Matrix.mul_add,Matrix.mul_smul,Space.insert_apply]
    apply hg.nonzero
    cases hd : Y.forest.active i
    · exact Or.inr (hs.distinct i (hp i hd hi))
    · exact Or.inl (hy.live i hd)
  · intro i
    rw [Matrix.mul_add,Matrix.mul_smul,Space.insert_apply]
    exact hg.oriented (hy.edges i) (Y.cover.parent_on i)
  · intro i j
    have ht := strict_count (hl.contains hy.live) hn
    have he' : Y.allowance c + (2*c+7) ≤ L.allowance c := by
      rw [Memory.allowance,allowance,←Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    exact (height_add (hv i j) (height_mul hy' (Space.insert_small he hw i j))).trans
      (by omega)

end Expansion
end Rank2.Forest
