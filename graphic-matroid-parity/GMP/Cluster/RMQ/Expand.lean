import GMP.Cluster.RMQ.Blocks

/-!
# Building all complete doubling levels
-/

namespace GMP.Cluster.RMQ

open GMP.Cost GMP.Reduction.ArrayCode

structure Progress (K J : ℕ) (g w : ℕ → ℕ) (j : ℕ) (s : State) : Prop where
  size : s.2.size = offset K (J+1)
  power : s.1 = 2^j
  table : Built K g w s.2 j

variable {K J j b : ℕ} {g w : ℕ → ℕ} {s : State} {a : Rows}

theorem Progress.initial (h : Progress K J g w j s) (lt : j < J) :
    Partial K g w j 0 s.2 := by
  have space := offset_mono K lt
  rw [show j.succ = j+1 from rfl] at space
  refine ⟨?_,h.table,?_⟩
  · rw [h.size,offset_succ K J]
    omega
  intro _ x
  exact (Nat.not_succ_le_zero _ (x.1.trans x.2)).elim

theorem merge_size (K j b : ℕ) (a : Rows) :
    (merge (phase K j) b a).1.size = a.size := by
  by_cases fit : b+(phase K j).2.2.1 ≤ (phase K j).1 <;>
    simp [merge,Cost.bind,Cost.add,branch,Cost.le,Cost.write,ret,fit]

theorem Progress.advance (h : Progress K J g w j s) (lt : j < J) :
    Progress K J g w (j+1) (RMQ.advance K j s).1 ∧ (RMQ.advance K j s).2 ≤ 11+22*K := by
  let P := fun b a => Partial K g w j b a ∧ a.size = offset K (J+1)
  have step (b) (hb : b < K) (a) (pa : P b a) :
      P (b+1) (merge (phase K j) b a).1 ∧ (merge (phase K j) b a).2 ≤ 20 := by
    obtain ⟨ok,price⟩ := pa.1.step hb
    exact ⟨⟨ok,(merge_size ..).trans pa.2⟩,price⟩
  obtain ⟨post,price⟩ := loop_bound P ⟨h.initial lt,h.size⟩ step
  have next : Built K g w (loop K (merge (phase K j)) s.2).1 (j+1) := by
    intro i le
    rcases le.eq_or_lt with eq|small
    · subst i; exact post.1.row
    exact post.1.done i (Nat.le_of_lt_succ small)
  simp only [RMQ.advance,Cost.bind,h.power,plan_eq,ret,show (phase K j).1 = K from rfl]
  exact ⟨⟨post.2,rfl,next⟩,by omega⟩

theorem expand_spec (h : Level K g w a 0 K) (sz : a.size = offset K (J+1)) :
    Built K g w (expand K J a).1 J ∧ (expand K J a).2 ≤ 2+J*(13+22*K) := by
  have init : Progress K J g w 0 (1,a) :=
    ⟨sz,rfl,fun i hi => by rw [Nat.eq_zero_of_le_zero hi]; exact h⟩
  obtain ⟨final,cost⟩ := loop_bound (Progress K J g w) init
    (fun _ lt _ hi => hi.advance lt)
  simp only [expand,Cost.bind,ret]
  rw [show 11+22*K+2 = 13+22*K by omega] at cost
  exact ⟨final.table,by change (loop J (advance K) (1,a)).2+0+1 ≤ _; omega⟩

end GMP.Cluster.RMQ
