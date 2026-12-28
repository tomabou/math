import GMP.Refresh.Tone

/-!
# Differences on both ends of a physical column

For a tree position, the two endpoint values differ precisely
on that position. For a nontree position the same comparison
computes the corresponding entry of the current panel.
-/

namespace GMP.Panels.FrozenChart.Bag

open GMP.Graphic GMP.Search GMP.Search.Names GMP.Refresh
open GMP.Search.Ordered.Input
open GMP.Panels (FrozenChart)
open UMP.HI Finset Matrix

variable {n m k i j : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
    {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
    {h : FrozenChart G s t k a} {u v : Node n m}
    {rank rank' rot rot' : ℕ → ℕ} {C E : SignalSpace n m}

variable (B : h.Bag) {B' : h.Bag}

local notation "heightAt" => Refresh.tone
local notation "residue" => Refresh.wave


theorem tone_edge (r : Tour.Realizes G B.activeAt rot rank)
    (row : B.basisFlag u = true) (hv : Ground h.roots v) :
    heightAt rank u (endsOf v false) + heightAt rank u (endsOf v true) =
      (if u = v then 1 else 0) + B.current v u := by
  have hu : Ground h.roots u := chosen_ground B.exchange.subset row
  have a : B.activeAt (edgeNo u) = true := (onTree_at u).trans row
  have l : endsOf v false < Tour.room n m := Tour.arc_lt (n+1) hv.bound false
  have t : endsOf v true < Tour.room n m := Tour.arc_lt (n+1) hv.bound true
  rw [tone_cross l t]
  cases w : B.basisFlag v with
  | false =>
    have ne : u ≠ v := fun eq => Bool.false_ne_true (w.symm.trans (eq ▸ row))
    rw [ite_eq_right ne,zero_add,B.current_sym,B.lookup_entry r row w hv]
  | true =>
    rw [B.current_same (w.trans row.symm),add_zero]
    obtain ⟨T,c⟩ := r.tree.separate _ hu.bound a
    have z := (r.coordinate hu.bound a c l t).trans
      ((c _ hv.bound ((onTree_at v).trans w)).trans edgeNo_injective.eq_iff)
    split
    · next e =>
      exact (show ∀ b : Bit, b ≠ 0 → b = 1 by decide) _ (z.mpr e.symm)
    next e =>
      exact not_not.mp (fun p => e (z.mp p).symm)

theorem wave_edge (r : Tour.Realizes G B.activeAt rot rank)
    (l : ∀ x, C x ≠ 0 → B.basisFlag x = true) (hv : Ground h.roots v) :
    residue rank C (endsOf v false) + residue rank C (endsOf v true) =
      (C + B.current *ᵥ C) v := by
  unfold Refresh.wave
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ u, ((if u = v then C u else 0) + B.current v u * C u) := by
      apply Finset.sum_congr rfl
      intro u _
      by_cases z : C u = 0
      · simp [z]
      rw [← mul_add,B.tone_edge r (l u z) hv,mul_add,mul_comm _ (B.current _ _)]
      simp only [mul_ite,mul_one,mul_zero]
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp [mulVec,dotProduct]

theorem active_ground (hi : i < 2*m+n) (yes : B.activeAt i = true) :
    ∃ x : Node n m, edgeNo x = i ∧ Ground h.roots x := by
  refine ⟨Names.decode n m (i+1),?_,chosen_ground B.exchange.subset yes⟩
  rw [edgeNo, Names.num_decode (Nat.succ_pos _) (by unfold GMP.Tree.capacity; omega)]
  omega

end GMP.Panels.FrozenChart.Bag

