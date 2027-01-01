import FastLDMI.Unroll.Tape

/-! # All intermediate layers are indexed by time -/
open Matrix Finset LDMI
namespace FastLDMI.Unroll
open Arbor Pulse
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {x y : Stripe V K} {D : Finset V} {P : Input V K} {L M : Matrix V V K}
  {r : List (Event V K)} {k : ℕ} {s : Fin k → Event V K}

structure Path (P : Input V K) (D : Finset V) (s : Fin k → Event V K) where
  x : ℕ → Stripe V K
  L : ℕ → Matrix V V K
  bottom : Bottom (x 0)
  valid : ∀ n, Valid P D (x n) (L n)
  step : ∀ i : Fin k, Step P D (x i) (L i) (s i) (x (i.val+1)) (L (i.val+1))

theorem Extracted.path (a : Extracted P D x L r y M) :
    ∃ w : Path P D r.get, w.x 0 = x ∧ w.L 0 = L ∧ w.x r.length = y ∧ w.L r.length = M := by
  induction a with
  | nil v b => exact ⟨⟨fun _ => x, fun _ => L,b,fun _ => v,fun i => Fin.elim0 i⟩,
      rfl,rfl,rfl,rfl⟩
  | @snoc r z N y M t a b ih =>
    obtain ⟨w,e,f,u,v⟩ := ih
    let X := fun n => if n ≤ r.length then w.x n else y
    let A := fun n => if n ≤ r.length then w.L n else M
    have h : ∀ n, Valid P D (X n) (A n) := by
      intro n; unfold X A; split
      · exact w.valid n
      exact b.valid
    have q : ∀ i : Fin (r ++ [t]).length,
        Step P D (X i) (A i) ((r ++ [t]).get i) (X (i.val+1)) (A (i.val+1)) := by
      intro i
      have l := i.isLt; simp only [List.length_append,List.length_singleton] at l
      rw [List.get_eq_getElem]
      by_cases d : i.val < r.length
      · simp only [X,A,if_pos d.le,if_pos (show i.val + 1 ≤ r.length from d),List.getElem_append_left d]
        exact w.step ⟨_,d⟩
      have j : i.val = r.length := by omega
      rw [List.getElem_append_right (by omega)]
      simpa only [X,A,j,if_pos le_rfl,if_neg (Nat.not_succ_le_self _),
        Nat.sub_self,List.getElem_cons_zero,u,v] using b
    refine ⟨⟨X,A,by simpa only [X,if_pos (Nat.zero_le _)] using w.bottom,h,q⟩,?_,?_,?_,?_⟩ <;>
      simp [X,A,e,f]

namespace Path
variable (w : Path P D s)
variable {i j : V} {t u : ℕ} {a b : Fin k}

theorem later (h : (w.x t).m i = (w.x t).m j) (v : t ≤ u) (c : u ≤ k) :
    (w.x u).m i = (w.x u).m j := by
  induction u, v using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact (w.step ⟨m,c⟩).finer (ih (by omega))

theorem together (e : i ∈ (s a).scope) (f : j ∈ (s a).scope) :
    (w.x (a.val+1)).m i = (w.x (a.val+1)).m j :=
  ((w.step a).scope _ |>.mp e).trans ((w.step a).scope _ |>.mp f).symm

include w in
theorem consistent (v : a < b) (e : i ∈ (s a).scope) (f : j ∈ (s a).scope) :
    i ∈ (s b).scope ↔ j ∈ (s b).scope :=
  (w.step b).closed (w.later (w.together e f) v b.isLt.le)

include w in
theorem laminar (v : a ≤ b) (e : i ∈ (s a).scope) (f : i ∈ (s b).scope) :
    (s a).scope ⊆ (s b).scope := by
  rcases v.eq_or_lt with rfl|u
  · exact Subset.rfl
  exact fun _ h => (w.consistent u e h).mp f

theorem earlier (e : (w.x t).m i ≠ (w.x t).m j) (c : t ≤ k) (v : a.val < t) :
    ¬ (i ∈ (s a).scope ∧ j ∈ (s a).scope) :=
  fun h => e (w.later (w.together h.1 h.2) v c)

include w in
theorem after (e : i ∈ (s a).scope) (f : j ∈ (s a).scope) (v : a ≤ b) :
    i ∈ (s b).scope ↔ j ∈ (s b).scope := by
  rcases v.eq_or_lt with rfl|u
  · exact iff_of_true e f
  exact w.consistent u e f

end Path
end
end FastLDMI.Unroll
