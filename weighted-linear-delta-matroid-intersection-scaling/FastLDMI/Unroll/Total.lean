import FastLDMI.Unroll.Height

/-! # Quantitative identities for the branch events -/
open Finset LDMI
namespace FastLDMI.Unroll
open Arbor
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {k : ℕ}
  {P : Input V K} {D : Finset V} {s : Fin k → Event V K}
  {x y : Stripe V K} {L M : Matrix V V K} {t : Event V K}

omit [Fintype V] [DecidableEq V] [Field K] in
theorem Bottom.height_zero (b : Bottom x) (i : V) : x.heightAt i = 0 := by
  unfold Stripe.heightAt
  cases e : x.nodes (x.m i) with
  | point => rfl
  | pair _ _ => rfl
  | fork l f u a => exact (b i _ _ _ _ e).elim

theorem Step.node (a : Step P D x L t y M) (i : V) (b : i ∈ t.scope) :
    ∃ l f u c, y.nodes (y.m i) = .fork l f u c ∧ t.len = l ∧
      x.m i = u.m i ∧ x.q i = u.q i ∧ x.nodes (x.m i) = c (u.m i) := by
  rw [a.scope] at b
  cases a with
  | @branch _ _ h l f u _ c o =>
    refine ⟨l,f,u,c,?_,rfl,?_,?_,?_⟩
    · rw [b]; exact o.tag
    · exact if_pos b
    · exact if_pos b
    · change y.m i = h at b
      simp only [opening,if_pos b,if_pos (o.sub b)]

theorem Step.ordinary (a : Step P D x L t y M) (i : V) (b : i ∈ t.scope) :
    P.mate i ≠ i := by
  rw [a.scope] at b
  cases a with
  | branch o => exact o.branch.ordinary i b

theorem Step.price (a : Step P D x L t y M) (i : V) :
    y.q i = if i ∈ t.scope then
      (if i = t.hub then x.q i + t.len else x.q i - t.len)
    else x.q i := by
  cases a with
  | @branch _ _ h l f u _ c o =>
    by_cases j : y.m i = h
    · simp only [emit,covers,mem_filter,mem_univ,true_and,opening,if_pos j]
      exact o.branch.prices i j
    simp [emit,covers,opening,j]

def across (s : Fin k → Event V K) (i : V) (n : ℕ) :=
  ∑ j : Fin k, if j.val < n ∧ i ∈ (s j).scope then (s j).len.toNat else 0

omit [Fintype V] [Field K] in
theorem across_step (s : Fin k → Event V K) (i : V) (t : Fin k) :
    across s i (t.val+1) = across s i t.val +
      if i ∈ (s t).scope then (s t).len.toNat else 0 := by
  let f (j : Fin k) := if i ∈ (s j).scope then (s j).len.toNat else 0
  have e (j : Fin k) :
      (if j.val < t.val+1 ∧ i ∈ (s j).scope then (s j).len.toNat else 0) =
      (if j.val < t.val ∧ i ∈ (s j).scope then (s j).len.toNat else 0) +
        if j = t then f t else 0 := by
    by_cases m : j = t
    · subst j; simp [f]
    simp only [if_neg m,add_zero,show j.val < t.val+1 ↔ j.val < t.val by omega]
  unfold across
  simp only [e,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
  rfl

theorem Path.total (w : Path P D s) (i : V) (n : ℕ) (h : n ≤ k) :
    (w.x n).heightAt i = across s i n := by
  induction n with
  | zero => simp [w.bottom.height_zero,across]
  | succ n ih =>
    let j : Fin k := ⟨n,h⟩
    rw [(w.step j).add_height,across_step _ _ j,ih (by omega)]

theorem Path.height {T : Store V K} (w : Path P D s) (e : w.x k = stripe T) (i : V) :
    T.heightAt i = ∑ j : Fin k, if i ∈ (s j).scope then (s j).len.toNat else 0 := by
  have y := w.total i k le_rfl
  simp only [across,Fin.isLt,true_and,e] at y
  exact y

theorem Path.area {T : Store V K} (w : Path P D s) (e : w.x k = stripe T) :
    (∑ i, T.heightAt i) = ∑ j : Fin k, (s j).scope.card*(s j).len.toNat := by
  simp only [w.height e]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter]
  simp

end FastLDMI.Unroll
