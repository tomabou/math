import GeneralMatching.Walk.CloseCode
import GeneralMatching.Walk.Contract

/-! 奇閉路の縮約の費用。祖先探索で実際に残った道の長さで評価する。 -/
namespace GM.Walk.P
open WM WM.Machine WM.Machine.Code Search Owner Alarm Visit
noncomputable section


abbrev CloseIn := (ℕ × ℝ × Cards) × ℕ × ℕ × Ports
abbrev EncloseIn := (ℕ × State) × ℕ × ℕ × Ports
abbrev Close := (ℕ × State) × (ℕ × ℕ) × Result

def freeze : Code ℝ (fun x : (ℕ × ℝ × Cards) × ℕ =>
    Walk.freeze x.1.1 x.1.2.1 x.1.2.2 x.2) :=
  let a := (arg.fst.fst.pair (arg.fst.snd.snd.pair arg.snd)).seq Alarm.P.read
  arg.snd.pair (((arg.fst.snd.fst.pair a).seq Alarm.P.value).seq silent)

def frozen : Code ℝ (fun x : CloseIn =>
    (verts x.2.2.2).map (Walk.freeze x.1.1 x.1.2.1 x.1.2.2)) :=
  (arg.snd.snd.snd.seq Priority.P.verts).map ((arg.fst.fst.pair arg.snd).seq freeze)

def closeRows : Code ℝ (fun x : CloseIn =>
    Walk.closeRows x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2.1 x.2.2.2) :=
  let s := (arg.fst.fst.pair (arg.fst.snd.snd.pair arg.snd.snd.fst)).seq Alarm.P.label
  let v := (arg.fst.snd.fst.pair (s.pair ((atom .zero).pair (atom .zero)))).seq active
  (arg.snd.fst.pair v).binary frozen .cons

def closeTable : Code ℝ (fun x : CloseIn =>
    Walk.closeTable x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2.1 x.2.2.2) :=
  (arg.fst.fst.pair (arg.fst.snd.snd.pair closeRows)).seq applyAll

theorem freeze_time (n : ℕ) (τ : ℝ) (h : Cards) (i : ℕ) :
    freeze.time ((n,τ,h),i) ≤ 151*n+190 := by
  have := Alarm.P.read_time n h i
  have := Alarm.P.value_time τ (Alarm.read n h i)
  have := silent_time (Alarm.value τ (Alarm.read n h i))
  unfold freeze; scalar_time; omega

theorem frozen_time (n : ℕ) (τ : ℝ) (h : Cards) (z k : ℕ) (c : Ports) :
    frozen.time ((n,τ,h),z,k,c) ≤ (151*n+320)*c.length+70 := by
  unfold frozen
  apply le_trans (map_le _ _ _ (151*n+215) ?_)
  · have := Priority.P.verts_time c
    scalar_time; rw [verts_length]; simp only [Nat.add_mul]; omega
  · intro i _; have := freeze_time n τ h i; scalar_time; omega

theorem closeRows_time (n : ℕ) (τ : ℝ) (h : Cards) (z k : ℕ) (c : Ports) :
    closeRows.time ((n,τ,h),z,k,c) ≤ (151*n+320)*c.length+151*n+390 := by
  have := frozen_time n τ h z k c
  have := Alarm.P.label_time n h k
  have := active_time τ (Alarm.label n h k) 0 0
  unfold closeRows; scalar_time; omega

theorem closeTable_time (n : ℕ) (τ : ℝ) (h : Cards) (z k : ℕ) (c : Ports) :
    closeTable.time ((n,τ,h),z,k,c) ≤ (382*n+455)*c.length+382*n+600 := by
  have := closeRows_time n τ h z k c
  have t := applyAll_time n h (Walk.closeRows n τ h z k c)
  rw [show (Walk.closeRows n τ h z k c).length = c.length+1 by simp [Walk.closeRows]] at t
  unfold closeTable; scalar_time; simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *
  omega

def enclose : Code ℝ (fun x : EncloseIn =>
    Walk.enclose x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2) :=
  let X := arg.fst.snd
  let n := arg.fst.fst
  let B := X.fst.snd
  let z := arg.snd.fst
  let c := arg.snd.snd.snd
  let tags := (n.pair (B.fst.snd.pair (z.pair c))).seq Owner.P.extend
  let t := ((n.pair (tags.pair z)).pair (B.fst.fst.pair c)).seq (Owner.P.switch true)
  let h := ((n.pair (X.fst.fst.pair B.snd.fst)).pair arg.snd).seq closeTable
  let r := (n.pair (B.snd.snd.pair (z.pair c))).seq addRing
  let b := ((n.pair (tags.pair z)).pair (X.snd.fst.snd.fst.pair c)).seq (Priority.P.adjust true)
  let log := (X.snd.snd.pair (z.pair c)).seq prepend
  let l := c.seq Priority.P.verts
  let v := ((atom (.flag false)).pair (n.pair (B.snd.fst.pair l))).seq chooseRoots
  (((t.pair tags).pair (h.pair r)).pair (b.pair log)).pair
    ((z.binary l .cons).pair (B.snd.snd.pair v))

def vacant : Code ℝ Walk.vacant :=
  (arg.snd.snd.snd.unary .head?).binary (nat 0) .getD
def close : Code ℝ (fun x : Close => Walk.close x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2) :=
  let a := arg.snd.snd
  let c := (a.fst.snd.pair (a.snd.snd.pair arg.snd.fst)).seq Search.P.around
  (arg.fst.pair ((arg.fst.snd.seq vacant).pair (a.fst.fst.pair c))).seq enclose


theorem enclose_time (n : ℕ) (X : State) (z k : ℕ) (c : Ports) :
    enclose.time ((n,X),z,k,c) ≤ 5000*(n+1)*(c.length+1) := by
  have := Owner.P.extend_time n X.1.2.1.2 z c
  have := Owner.P.switch_time true n (Owner.extend n X.1.2.1.2 z c) z X.1.2.1.1 c
  have := Priority.P.adjust_time true n (Owner.extend n X.1.2.1.2 z c) z X.2.1.2.1 c
  have := closeTable_time n X.1.1 X.1.2.2.1 z k c
  have := addRing_time n X.1.2.2.2 z c
  have := prepend_time X.2.2 z c
  have := Priority.P.verts_time c
  have := chooseRoots_time false n X.1.2.2.1 (verts c)
  unfold enclose; scalar_time
  simp only [verts_length,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *
  omega

theorem close_time (n : ℕ) (X : State) (j e : ℕ) (a : Result) :
    close.time ((n,X),(j,e),a) ≤ 12000*square n*(Search.len a+1) := by
  have h := enclose_time n X (Walk.vacant X) a.1.1 (Search.around a.1.2 a.2.2 j e)
  rw [around_length] at h
  have := Search.P.around_time a.1.2 a.2.2 j e
  have := Nat.mul_le_mul_right (Search.len a+1) (square_le n)
  unfold close vacant; scalar_time
  simp only [nat_time,Walk.vacant,Search.len,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,
    Nat.mul_assoc,Nat.mul_left_comm n 2] at *
  omega

end
end GM.Walk.P
