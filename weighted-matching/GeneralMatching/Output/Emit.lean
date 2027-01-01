import GeneralMatching.Output.RowsCode

/-! 生きている節点の列を一度復元し、根の列挙と価格表の再構築に共用する。 -/
namespace GM.Output
open Finset WM Search Owner Alarm Visit Walk
noncomputable section

def collect (n : ℕ) (file : Files) (t : Atlas) (h : Cards) (l : List ℕ) (z : Search.Result) :=
  untouched n file t h l ++ rotated n h (bag n (both z)) l

def assemble (n : ℕ) (file : Files) (t : Atlas) (h : Cards) (τ : ℝ)
    (w : Listing) (e : ℕ) (z : Search.Result) : Finish.Situation :=
  let roots := rootIds n (parents n w) w
  (w,Trie.table n (amounts n τ h w),e :: collect n file t h roots z)

def emit (q : Walk.Context × Walk.State × ℕ × Search.Result) : Finish.Situation :=
  let n := q.1.1.1
  let X := q.2.1
  let B := X.1.2
  let w := replay n B.2.2 X.2.2.1
  assemble n q.1.2.1 B.1.1 B.2.1 X.1.1 w q.2.2.1 q.2.2.2

end
end GM.Output

namespace GM.Output.P
open WM WM.Machine WM.Machine.Code Search Owner Alarm Visit Walk
noncomputable section

def collect : Code ℝ (fun x : Sources × List ℕ × Search.Result =>
    Output.collect x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 x.2.1 x.2.2) :=
  let n := arg.fst.fst.fst
  let a := (arg.fst.pair arg.snd.fst).seq untouched
  let b := (n.pair (arg.snd.snd.seq both)).seq GM.P.bag
  a.append (((n.pair (arg.fst.snd.snd.pair b)).pair arg.snd.fst).seq rotated)

def assemble : Code ℝ (fun x : (Sources × ℝ) × Listing × ℕ × Search.Result =>
    Output.assemble x.1.1.1.1 x.1.1.1.2 x.1.1.2.1 x.1.1.2.2 x.1.2 x.2.1 x.2.2.1 x.2.2.2) :=
  let n := arg.fst.fst.fst.fst
  let w := arg.snd.fst
  let parents := (n.pair w).seq GM.P.parents
  let roots := (n.pair (parents.pair w)).seq GM.P.rootIds
  let money := ((n.pair (arg.fst.snd.pair arg.fst.fst.snd.snd)).pair w).seq amounts
  let pairs := (arg.fst.fst.pair (roots.pair arg.snd.snd.snd)).seq collect
  w.pair (((n.pair money).seq Trie.P.table).pair (arg.snd.snd.fst.binary pairs .cons))

def emit : Code ℝ Output.emit :=
  let n := arg.fst.fst.fst
  let X := arg.snd.fst
  let B := X.fst.snd
  let w := (n.pair (B.snd.snd.pair X.snd.snd.fst)).seq Walk.P.replay
  let src := (n.pair arg.fst.snd.fst).pair (B.fst.fst.pair B.snd.fst)
  ((src.pair X.fst.fst).pair (w.pair arg.snd.snd)).seq assemble

theorem collect_time (n : ℕ) (file : Files) (t : Atlas) (h : Cards) (l : List ℕ)
    (z : Search.Result) :
    collect.time (((n,file),t,h),l,z) ≤
      2200*square n*l.length + (231*n+280)*(Output.both z).length + 250 := by
  have := untouched_time n file t h l
  have := rotated_time n h (bag n (Output.both z)) l
  have := both_time z
  have := GM.P.bag_time n (Output.both z)
  have le : (Output.untouched n file t h l).length ≤ l.length := by
    rw [Output.untouched,List.length_map]; exact List.length_filter_le ..
  have := Nat.mul_le_mul_right l.length (square_pos n)
  unfold collect
  apply le_trans (append_le _ _ _)
  scalar_time
  simp only [Nat.add_mul,Nat.mul_assoc,Nat.one_mul] at *; omega

theorem assemble_time (n : ℕ) (file : Files) (t : Atlas) (h : Cards) (τ : ℝ)
    (w : Listing) (e : ℕ) (z : Search.Result) (size : cells w ≤ w.length) :
    assemble.time ((((n,file),t,h),τ),w,e,z) ≤
      3200*square n*w.length + (231*n+280)*(Output.both z).length + 540 := by
  let p := parents n w
  let l := rootIds n p w
  have := GM.P.parents_time n w
  have := GM.P.rootIds_time n p w
  have := collect_time n file t h l z
  have := amounts_time n τ h w
  have ht := Trie.P.table_time (W:=ℝ) n (Output.amounts n τ h w)
  rw [Output.amounts,List.length_map] at ht
  have le : l.length ≤ w.length :=
    (List.length_filter_le ..).trans_eq (by simp [numbered])
  have := Nat.mul_le_mul_left (square n) le
  have := Nat.mul_le_mul_left n size
  have := Nat.mul_le_mul_right w.length (square_le n)
  unfold assemble; scalar_time
  simp only [p,l,Output.amounts,Nat.add_mul,Nat.mul_assoc,Nat.one_mul] at *; omega

end
end GM.Output.P
