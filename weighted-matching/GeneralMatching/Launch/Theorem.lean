import GeneralMatching.Launch.Code

/-! 増加一回の初期化。空の入力についても、定数費用を含めて評価する。 -/
namespace GM.Launch
open Finset WM Search Owner Alarm Visit Walk
noncomputable section

namespace P

theorem launch_time (n m : ℕ) (w : GM.Edges) (b : Files) (x : Finish.Situation) :
    launch.time ((n,m,w,b),x) ≤
      6000*square n*(x.2.2.length+x.1.length+cells x.1+4*m+
        (Launch.roots n x.1).length+w.length+1) := by
  have := index_time n x.1
  have := prepare_time n b x (Launch.index n x.1)
  have := startAt_time n m w b x.1 (Launch.prepare n b x (Launch.index n x.1))
  have := Nat.mul_le_mul_right x.1.length (square_le n)
  have := Nat.mul_le_mul_right (cells x.1) (square_le n)
  have := Nat.mul_le_mul_right (4*m) (square_le n)
  have := Nat.mul_le_mul_right w.length (square_le n)
  have := square_le n
  unfold launch; scalar_time
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.one_mul,Nat.mul_one] at *
  omega

end P

variable {n m d : ℕ} {G : Network} {w : GM.Edges} {b : Files} {x : Finish.Situation}

theorem launch_cost {F : Tree} {K : Cycles} {y : ℕ → ℝ}
    (g : Finish.Domain n m w b G) (h : Finish.Holds n G x d F K y) :
    P.launch.time ((n,m,w,b),x) ≤ 42000*square n*2^n := by
  have sm := h.small g
  have len := h.order.list.bound sm
  have count := h.order.count h.sound.toDesign
  have roots := (roots_ok h.order h.sound.toDesign sm).bound (sm.sub F.roots)
  obtain ⟨S,sub,pair,_,_⟩ := h.pairs
  have matching := (sm.sub (sub.trans F.roots)).card
  rw [pair.card] at matching
  have := g.room
  have := g.bound
  have pos : 1 ≤ 2^n := Nat.pow_pos (by decide)
  apply (P.launch_time ..).trans
  rw [show 42000*square n*2^n = 6000*square n*(7*2^n) by ring]
  exact Nat.mul_le_mul_left _ (by omega)

theorem launch_spec (g : Finish.Domain n m w b G) (h : Finish.Valid n G x d) :
    let a := launch ((n,m,w,b),x)
    Resources a.1 G ∧ (∃ M, Good a.1 G d a.2 M) ∧
      P.launch.time ((n,m,w,b),x) ≤ 10000000*square n*2^n := by
  obtain ⟨F,K,y,h⟩ := h
  obtain ⟨u,v⟩ := launch_ok g h
  exact ⟨u,v,(launch_cost g h).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))⟩

end
end GM.Launch
