import GMP.Refresh.Resonance

/-!
# Factorization through incidence

All tokens at the same vertex carry the same value.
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


theorem tone_home (r : Tour.Realizes G B.activeAt rot rank)
    (row : B.basisFlag u = true) (i : ℕ) :
    heightAt rank u i = heightAt rank u (Tour.home G (clip n m i)) := by
  have hu : Ground h.roots u := chosen_ground B.exchange.subset row
  have a : B.activeAt (edgeNo u) = true := (onTree_at u).trans row
  obtain ⟨S,c⟩ := r.tree.separate _ hu.bound a
  have l := clip_lt n m i
  have d := r.rotation.fit _ l
  have t := d.trans_le r.rotation.size
  have z := r.coordinate hu.bound a c l t
  rw [r.rotation.vertices _ d] at z
  have eq : heightAt rank u i = heightAt rank u (clip n m i) := by
    rw [Refresh.tone,Refresh.tone,clip_ok l]
  rw [eq]
  apply (show ∀ a b : Bit, a+b = 0 → a = b by decide)
  rw [tone_cross l t]
  exact not_not.mp (fun e => z.mp e Iff.rfl)

theorem wave_home (r : Tour.Realizes G B.activeAt rot rank)
    (l : ∀ x, C x ≠ 0 → B.basisFlag x = true) (i : ℕ) :
    residue rank C i = residue rank C (Tour.home G (clip n m i)) := by
  apply Finset.sum_congr rfl
  intro u _
  by_cases z : C u = 0
  · simp [z]
  rw [B.tone_home r (l u z) i]

theorem wave_ends (r : Tour.Realizes G B.activeAt rot rank)
    (l : ∀ x, C x ≠ 0 → B.basisFlag x = true) (hv : Ground h.roots v) (b : Bool) :
    residue rank C (Tour.home G (endsOf v b)) = residue rank C (endsOf v b) := by
  have t : endsOf v b < Tour.room n m := Tour.arc_lt (n+1) hv.bound b
  have x := B.wave_home r l (endsOf v b)
  rw [clip_ok t] at x
  exact x.symm

theorem voice_path (r : Tour.Realizes G B.activeAt rot rank)
    (l : ∀ x, C x ≠ 0 → B.basisFlag x = true) (hv : Ground h.roots v) :
    Four.Path (voice rank C) (endsOf v false) (endsOf v true) ↔
      (C + B.current *ᵥ C) v ≠ 0 := by
  rw [← B.wave_edge r l hv]
  exact (show ∀ a b : Bit, (decide (a ≠ 0) ≠ decide (b ≠ 0)) ↔ a+b ≠ 0 by decide) _ _

end GMP.Panels.FrozenChart.Bag

