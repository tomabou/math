import Rank2.RightBasis.Join

/-! One ordered elimination, followed by an explicit scan of the saved
row flags. The new basis data are the indices, with no field elements. -/
set_option autoImplicit false
namespace Rank2.RightBasis
open Pencil UniformMM Run
variable {n p m k C b : ℕ} {K : Type} [Field K] {g : Gauge K}
    {a : Data n p m K} {B : Config} {u : Book m} {D s : ℝ}

def prepare (h : K → ℕ) (a : Data n p m K) (u : Book m) :
    Run (Array2 K u.count (n*p)) :=
  (construct h a u).bind fun x =>
    collect fun j => Run.step (x.get j.rev) 4

def reorderCost (n p : ℕ) :=
  fieldCost n p (groupCap n p) + (2+groupCap n p*9)

theorem prepared (ha : InputBound g b a) (hu : u.count ≤ groupCap n p) :
    ∃ x, Meets (prepare (height g) a u) x (reorderCost n p) (fieldPeak b) ∧
    graph x = reversed a u ∧ Small g (fieldPeak b) (reversed a u) := by
  let r := construct (height g) a u
  obtain ⟨he,hw,hb,hx⟩ := construct_ok ha u
  have hc : Meets r r.val (fieldCost n p (groupCap n p)) (fieldPeak b) :=
    ⟨rfl,hw.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hu) _),hb⟩
  have hf (j : Fin u.count) : Meets (Run.step (r.val.get j.rev) 4) (r.val.get j.rev) 4 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  refine ⟨_,(hc.bind (collected hf)).weaken ?_ (by simp),?_,hx.submatrix _ _⟩
  · unfold reorderCost
    exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_right _ hu) _) _
  · ext i j : 1
    rw [reversed,← he]
    simp only [graph,Matrix.of_apply,Matrix.submatrix_apply,ofFn_at]
    rfl

variable [DecidableEq K]

def reduce (B : Config) (h : K → ℕ) (a : Data n p m K) (u : Book m) : Run (Book m) :=
  (prepare h a u).bind fun x =>
    (UniformElim.report B (groupCap n p) h x).bind fun y =>
      filterRows u y.2.1.get u.count le_rfl

noncomputable def groupFee (D s : ℝ) (n p : ℕ) :=
  let N := groupCap n p
  reorderCost n p + (⌊(D+66)*(N:ℝ)^s⌋₊ + (3+N*retainCost N))

def groupPeak (C n p b : ℕ) :=
  let N := groupCap n p
  fieldPeak b + Elim.limit (4*N) (fieldPeak b) (C*(4*N))


set_option maxHeartbeats 800000 in
theorem reduce_ok (hmm : UniformMM.Solves B C 1 1 1 s) (he : UniformElim.Solves B C D s)
    (hs : 2 ≤ s) (ha : InputBound g b a) (hu : Loose a u k) (hc : u.count ≤ groupCap n p) :
    ∃ v, Meets (reduce B (height g) a u) v (groupFee D s n p) (groupPeak C n p b) ∧
          Ready a v k := by
  let N := groupCap n p
  obtain ⟨x,hx,hg,hb⟩ := prepared ha hc
  rw [← hg] at hb
  have hN : 0 < N := by unfold N groupCap boundDim;omega
  have hp : n*p ≤ N := by unfold N groupCap boundDim;omega
  let r := UniformElim.report B N (height g) x
  obtain ⟨hsel,hp',_,hw,hh⟩ := he.ordered_report (M:=x) hmm hs hN hc hp hb
  rw [hg] at hsel hp'
  obtain ⟨v,hv,hf⟩ := filterRows_ok hu.order r.val.2.1.get u.count le_rfl
  have hr : Meets r r.val ⌊(D+66)*(N:ℝ)^s⌋₊ (Elim.limit (4*N) (fieldPeak b) (C*(4*N))) :=
    ⟨rfl,Nat.le_floor hw,hh⟩
  refine ⟨v,?_,hf.basis hu hsel hp'⟩
  unfold reduce
  have h' := hr.bind (f:=fun y => filterRows u y.2.1.get u.count le_rfl) hv
  have h'' := hx.bind (f:=fun z => (UniformElim.report B N (height g) z).bind fun y =>
    filterRows u y.2.1.get u.count le_rfl) h'
  refine h''.weaken ?_ ?_
  · refine Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
      (Nat.mul_le_mul hc ?_) _) _) _
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _
  · simp only [groupPeak, Nat.max_zero,N]
    exact max_le (Nat.le_add_right ..) (Nat.le_add_left ..)

end Rank2.RightBasis

