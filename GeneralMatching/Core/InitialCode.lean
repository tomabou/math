import GeneralMatching.Core.Initial

/-! 初期価格の一走査と各頂点の初期化。 -/
namespace GM.P
open WM WM.Machine WM.Machine.Code
noncomputable section

def initialPrice : Code ℝ GM.initialPrice :=
  let e := arg.snd.snd.snd.snd.snd
  backward arg (atom .zero) (branch (e.binary arg.snd.fst .le) e arg.snd.fst)

def initList : Code ℝ (fun V : ℕ => (List.range V).map (fun i => (i,([]:Ports)))) :=
  range.map (arg.snd.pair (atom .nil))

def fillPrice : Code ℝ (fun x : ℝ × ℕ => (x.2,x.1)) := arg.snd.pair arg.fst

def startState : Code ℝ (fun x : ℕ × ℕ × GM.Edges => GM.startState x.1 x.2.1 x.2.2) :=
  let b := (arg.fst.pair ((arg.snd.snd.seq initialPrice).pair (arg.snd.fst.seq range))).seq
    (build fillPrice)
  (arg.snd.fst.seq initList).pair (b.pair ((atom .empty).pair
    ((atom .empty).pair ((atom .empty).pair (atom .nil)))))

theorem initialPrice_time (w : GM.Edges) : initialPrice.time w ≤ 65*w.length+10 := by
  unfold initialPrice
  apply le_trans (backward_le _ _ _ _ 40 ?_)
  · scalar_time; omega
  · intros; scalar_time; split <;> omega

theorem initList_time (V : ℕ) : initList.time V ≤ 100*V+45 := by
  have := range_time (W:=ℝ) V
  unfold initList
  apply le_trans (map_le _ _ _ 8 ?_)
  · rw [List.length_range]; omega
  · intros; scalar_time; omega

theorem startState_time (n V : ℕ) (w : GM.Edges) :
    startState.time (n,V,w) ≤ (231*n+340)*V+65*w.length+170 := by
  have := initialPrice_time w
  have := initList_time V
  have := range_time (W:=ℝ) V
  have := build_time fillPrice n (GM.initialPrice w) (List.range V) 8
    (by intros; unfold fillPrice; scalar_time; omega)
  unfold startState; scalar_time; simp only [List.length_range,Nat.add_mul] at *; omega

end
end GM.P

