import FastLDMI.TS2.Buckets.Rise

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Compress
noncomputable section
namespace Buckets

open Pulse (ref read put tab cons roll plus test test_val test_time bind_val bind_time ref_val ref_time
  roll_val roll_le tab_val tab_le restrict_val restrict_time)
variable {V : Type} [DecidableEq V] {n l j k : ℕ} {L M : List V}
    {w : V → ℕ} {D : Finset V} {x y : V} {d : Axis V}


def work (L : List V) (w : V → ℕ) (u : V → ℕ) := roll L ref (0,0,u) (step w)

theorem work_time (L : List V) (w u : V → ℕ) : (work L w u).time ≤ 3+L.length*47 :=
  roll_le (n:=1) _ _ _ (fun _ => le_rfl) (step_time w)

theorem work_ok (g : L.Pairwise fun i j => w j ≤ w i) (a : L.Nodup) (u : V → ℕ) :
    Monotone w L (work L w u).val := by
  induction L with
  | nil =>
    change Monotone w [] (0,0,u)
    constructor <;> simp
    exact fun _ h => h.ne'
  | cons i L ih =>
    rw [List.nodup_cons] at a
    rw [List.pairwise_cons] at g
    exact (ih g.2 a.2).push a.1 g.1

def rank (d : Axis V) (n : ℕ) (w : V → ℕ) := do
  let L ← sort n d.indices w
  let u ← tab d fun _ => ref 0
  let v ← work L w u
  let t ← Pulse.snd v
  Pulse.snd t

theorem rank_ok (b : ∀ i, w i < n) (m : ∀ i, 0 < w i ↔ i ∈ D) (d : Axis V) :
    Priority D w (rank d n w).val ∧ (rank d n w).time ≤ 30 + n*23 + d.len*101 := by
  obtain ⟨q,t⟩ := sort_ok d.nodup (fun i _ => b i)
  let L := (sort n d.indices w).val
  let z := (tab d fun _ => ref 0).val
  have y := work_ok q.sorted q.uniq z
  have hit (i : V) : i ∈ L := q.mem.mpr (List.mem_toFinset.mpr (d.contains i))
  constructor
  · refine ⟨fun i a => y.pos i (hit i) ((m i).mpr a),?_,fun i _ => y.low i (hit i),
      fun i _ j _ e => y.higher i (hit i) j (hit j) e⟩
    intro i _ v p l
    obtain ⟨j,r,a⟩ := y.sees v p (le_trans l.le (y.upto _ (hit i)))
    exact ⟨j,(m j).mp (p.trans_le (a.symm.le.trans (y.low _ r))),a⟩
  have w₁ := tab_le d (p:=fun _ => ref (0 : ℕ)) (n := 1) (fun _ => le_rfl)
  have w₂ := work_time L w z
  have h : L.length = d.indices.length :=
    q.length.trans (List.toFinset_card_of_nodup d.nodup)
  rw [h] at w₂
  simp only [rank,bind_time,Pulse.snd]
  change _ + 1 + (_ + 1 + ((work L w z).time + 1 + _)) ≤ _
  unfold Axis.len at *
  omega

end Buckets

end
end FastLDMI.TS2
