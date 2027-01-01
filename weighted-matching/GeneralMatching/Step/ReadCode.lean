import GeneralMatching.Step.Amounts

/-! 二つの符号を持つ輸送頂点から位置ごとに価格を読み出す。 -/
namespace GM
def square (n : ℕ) := (n+1)^2
theorem square_pos (n : ℕ) : 1 ≤ square n := Nat.succ_le_of_lt (by unfold square; positivity)
theorem square_le (n : ℕ) : n+1 ≤ square n := by
  rw [square,sq]; exact Nat.le_mul_of_pos_right _ (by omega)
end GM

namespace GM.P
open WM WM.Machine WM.Machine.Code
noncomputable section

def solution : Code ℝ (fun x : Twin.Result × ℕ => GM.solution x.1 x.2) := Twin.P.look

theorem solution_time (a : Twin.Result) (i : ℕ) :
    solution.time (a,i) ≤ 2200*square a.1.1+250 := Twin.P.look_time a i

abbrev AtVar := (ℕ × Indices × Twin.Result) × ℕ

def raiseAt : Code ℝ (fun x : AtVar => GM.raiseAt x.1.1 x.1.2.1 x.1.2.2 x.2) :=
  let t := (arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd)).seq existsAt
  arg.snd.pair (branch t nilMoney ((arg.fst.snd.snd.pair (arg.snd.seq auxId)).seq solution))

def lowerAt : Code ℝ (fun x : AtVar => GM.lowerAt x.1.1 x.1.2.1 x.1.2.2 x.2) :=
  let p := (arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd)).seq priorId
  let a := (arg.fst.snd.snd.pair p).seq solution
  let b := (arg.fst.snd.snd.pair (arg.snd.seq varId)).seq solution
  arg.snd.pair ((a.pair b).seq subMoney)

def shifts : Code ℝ (fun x : ℕ × Indices × Listing × Twin.Result =>
    GM.shifts x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  let a := arg.fst.pair ((arg.fst.pair (arg.snd.fst.pair arg.snd.snd.snd)).pair
    (arg.snd.snd.fst.seq numbered))
  (a.seq (build raiseAt)).pair (a.seq (build lowerAt))

theorem raiseAt_time (n : ℕ) (p : Indices) (a : Twin.Result) (hn : a.1.1 = n) (i : ℕ) :
    raiseAt.time ((n,p,a),i) ≤ 2750*square n := by
  have := existsAt_time n p i
  have := auxId_time i
  have := nilMoney_time ((n,p,a),i)
  have := solution_time a (Move.auxId i)
  rw [hn] at this
  have := square_le n
  unfold raiseAt; scalar_time; split <;> omega

theorem lowerAt_time (n : ℕ) (p : Indices) (a : Twin.Result) (hn : a.1.1 = n) (i : ℕ) :
    lowerAt.time ((n,p,a),i) ≤ 5500*square n := by
  have := priorId_time n p i
  have := varId_time i
  have up := solution_time a (GM.priorId n p i)
  have old := solution_time a (Move.varId i)
  have := subMoney_time (GM.solution a (GM.priorId n p i)) (GM.solution a (Move.varId i))
  rw [hn] at up old
  have := square_le n
  unfold lowerAt; scalar_time; omega

theorem shifts_time (n : ℕ) (p : Indices) (l : Listing) (a : Twin.Result) (hn : a.1.1 = n) :
    shifts.time (n,p,l,a) ≤ 9200*square n*l.length+145 := by
  have := numbered_time l
  have x := build_time raiseAt n (n,p,a) (GM.numbered l) (2750*square n)
    (fun _ _ => raiseAt_time _ _ _ hn _)
  have y := build_time lowerAt n (n,p,a) (GM.numbered l) (5500*square n)
    (fun _ _ => lowerAt_time _ _ _ hn _)
  have := Nat.mul_le_mul_right l.length (square_le n)
  unfold shifts; scalar_time
  simp only [Nat.add_mul,Nat.mul_assoc,GM.numbered,List.length_map,Nat.one_mul] at *
  omega

end
end GM.P

