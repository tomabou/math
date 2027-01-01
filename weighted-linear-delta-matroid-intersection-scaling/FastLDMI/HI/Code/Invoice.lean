import FastLDMI.HI.Code.ShortCircuit

/-! # Charging all completed rows and the final probe -/
namespace FastLDMI.HI.Indexed
open LDMI Finset Sum Code

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] [Field K] [DecidableEq K]
    {B : Board T I R K} {D : Directory (V T I R)} {lo n d : ℕ}
    {axis : Axis I} {u : V T I R} {j : I ⊕ V T I R} {t : ℕ → ℕ}
    (h : Indexed B D)
local notation "W" => V T I R
local notation "N" => size T I R
include h

theorem hit_rank (m : n < Fintype.card W) (e : B.slot d axis D n = some (u,j)) :
    B.rank u = n := by
  obtain ⟨x,q,k⟩ := h.all m
  rw [Board.slot,k] at e
  by_cases a : x ∈ B.assigned
  · simp only [if_pos a] at e
    cases p : B.row d axis D x with
    | none => simp [p] at e
    | some v =>
      rw [p] at e
      cases Option.some.inj e
      exact q
  simp [a] at e

variable (cost : ∀ i, t i ≤ 2100*(1+toll B D d i))
include cost

omit [Field K] [DecidableEq K] in
theorem subtotal (m : n ≤ Fintype.card W) :
    ∑ i ∈ Ico lo n, (t i+5) ≤ 2200*(N + B.costPrefix d lo n) := by
  calc
    _ ≤ ∑ i ∈ Ico lo n, (2105 + 2100 * toll B D d i) := by
      apply sum_le_sum
      intro i _
      have := cost i
      omega
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,Nat.card_Ico,smul_eq_mul,← mul_sum]
      have := h.charge_tolls (d := d) (lo := lo) m
      unfold size
      omega

theorem invoice (S : Session T I R K) (eq : S.board = B) :
    let ans := B.test d lo axis D (Fintype.card W)
    searchTime (B.slot d axis D) t (HI.interval lo (Fintype.card W)) ≤
      5000 * (N + B.costPrefix d lo (S.untilRow ans)) := by
  dsimp only
  have pos : 0 < N := size.pos
  cases e : B.test d lo axis D (Fintype.card W) with
  | none =>
    apply (search_full _ _ _ _).trans
    rw [Session.untilRow]
    have := h.subtotal cost (lo := lo) (n := Fintype.card W) le_rfl
    omega
  | some a =>
    obtain ⟨u,j⟩ := a
    obtain ⟨r,l,g,hit,_⟩ := interval_pick e
    apply (search_until l g hit t).trans
    rw [Session.untilRow,eq,h.hit_rank g hit]
    have := h.subtotal cost (lo := lo) g.le
    have b : toll B D d r < N := (h.toll_bound d r).trans_lt size.support
    have := cost r
    omega

end FastLDMI.HI.Indexed
