import GeneralMatching.Step.ReadCode

/-! 価格の更新アルゴリズム。本体の走査と各呼出しの評価。 -/
namespace GM.P
open WM WM.Machine WM.Machine.Code
noncomputable section

def subtractAt : Code ℝ (fun x : (ℕ × Bank × Bank) × ℕ =>
    GM.subtractAt x.1.1 x.1.2.1 x.1.2.2 x.2) :=
  let v := (arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd)).seq coin
  let r := (arg.fst.fst.pair (arg.fst.snd.snd.pair arg.snd)).seq coin
  arg.snd.pair ((v.pair r).seq subMoney)

abbrev GapsIn := ℕ × Indices × Listing × Bank × Bank
def gaps : Code ℝ (fun x : GapsIn => GM.gaps x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) :=
  let l := arg.snd.snd.fst
  let y := (arg.fst.pair ((arg.fst.pair arg.snd.snd.snd).pair (l.seq numbered))).seq
    (build subtractAt)
  (arg.fst.pair (arg.snd.fst.pair (l.pair y))).seq heights

def slackAbove : Code ℝ (fun x : ℕ × Indices × Bank × ℕ =>
    GM.slackAbove x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  let e := arg.fst.pair (arg.snd.fst.pair arg.snd.snd.snd)
  branch (e.seq existsAt) ((arg.fst.pair (arg.snd.snd.fst.pair (e.seq locate))).seq coin) nilMoney

def leftOver : Code ℝ (fun x : Money × Money => Move.leftOver x.1 x.2) :=
  (nilMoney.pair subMoney).seq maxMoney

abbrev DistIn := ℕ × Indices × Bank × Bank × Bank
def distribute : Code ℝ (fun x : DistIn × Named =>
    GM.distribute x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2) :=
  let b := arg.fst.snd.snd
  let y := (arg.fst.fst.pair (b.fst.pair arg.snd.fst)).seq coin
  let s := (arg.fst.fst.pair (b.snd.fst.pair arg.snd.fst)).seq coin
  let h := (arg.fst.fst.pair (arg.fst.snd.fst.pair (b.snd.snd.pair arg.snd.fst))).seq slackAbove
  let e := (s.pair h).seq leftOver
  arg.snd.fst.pair (branch (arg.snd.seq fork) ((y.pair e).seq minMoney) e)

def decreases : Code ℝ (fun x : GapsIn => GM.decreases x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) :=
  let l := arg.snd.snd.fst
  let a := (arg.fst.pair (l.pair arg.snd.snd.snd.snd)).seq totals
  let p := arg.fst.pair (arg.snd.fst.pair (arg.snd.snd.snd.fst.pair (a.pair gaps)))
  (arg.fst.pair (p.pair l)).seq (build distribute)

def changeAt : Code ℝ (fun x : (ℕ × Bank × Bank × Bank) × ℕ =>
    GM.changeAt x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2) :=
  let v := (arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd)).seq coin
  let b := (arg.fst.fst.pair (arg.fst.snd.snd.fst.pair arg.snd)).seq coin
  let r := (arg.fst.fst.pair (arg.fst.snd.snd.snd.pair arg.snd)).seq coin
  arg.snd.pair ((v.pair ((b.pair r).seq subMoney)).seq addMoney)

def refresh : Code ℝ (fun x : ℕ × Listing × Bank × Bank × Bank =>
    GM.refresh x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) :=
  (arg.fst.pair ((arg.fst.pair arg.snd.snd).pair (arg.snd.fst.seq numbered))).seq (build changeAt)

def normalize : Code ℝ (fun x : ℕ × Indices × Listing × Bank × ShiftData =>
    GM.normalize x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) :=
  let l := arg.snd.snd.fst
  let v := arg.snd.snd.snd.fst
  let b := arg.snd.snd.snd.snd.fst
  let r := (arg.fst.pair (arg.snd.fst.pair (l.pair (v.pair arg.snd.snd.snd.snd.snd)))).seq decreases
  b.pair (r.pair ((arg.fst.pair (l.pair (v.pair (b.pair r)))).seq refresh))

def movement : Code ℝ (fun x : ℕ × Indices × Listing × Answered =>
    GM.movement x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  let l := arg.snd.snd.fst
  let v := arg.snd.snd.snd
  let d := (arg.fst.pair (arg.snd.fst.pair (l.pair v.snd))).seq shifts
  (arg.fst.pair (arg.snd.fst.pair (l.pair (v.fst.fst.pair d)))).seq normalize

theorem subtractAt_time (n : ℕ) (v r : Bank) (i : ℕ) :
    subtractAt.time ((n,v,r),i) ≤ 302*n+190 := by
  have := coin_time n v i
  have := coin_time n r i
  have := subMoney_time (GM.coin n v i) (GM.coin n r i)
  unfold subtractAt; scalar_time; omega

theorem gaps_time (n : ℕ) (p : Indices) (l : Listing) (v r : Bank) :
    gaps.time (n,p,l,v,r) ≤ (1368*n+935)*l.length+150 := by
  have := numbered_time l
  have := build_time subtractAt n (n,v,r) (GM.numbered l) (302*n+190)
    (fun _ _ => subtractAt_time ..)
  have := heights_time n p l (GM.build n (GM.numbered l) (fun i => GM.subtractAt n v r i))
  unfold gaps; scalar_time
  simp only [Nat.add_mul,Nat.mul_assoc,GM.numbered,List.length_map] at *
  omega

theorem slackAbove_time (n : ℕ) (p : Indices) (h : Bank) (i : ℕ) :
    slackAbove.time (n,p,h,i) ≤ 453*n+230 := by
  have := locate_time n p i
  have := existsAt_time n p i
  have := coin_time n h (GM.locate n p i)
  have := nilMoney_time (n,p,h,i)
  unfold slackAbove; scalar_time; split <;> omega

theorem leftOver_time (x y : Money) : leftOver.time (x,y) ≤ 112 := by
  have := subMoney_time x y
  have := nilMoney_time (x,y)
  have := maxMoney_time 0 (x-y)
  unfold leftOver; scalar_time; omega

theorem distribute_time (n : ℕ) (p : Indices) (v s h : Bank) (a : Named) :
    distribute.time ((n,p,v,s,h),a) ≤ 755*n+660 := by
  have := coin_time n v a.1
  have := coin_time n s a.1
  have := slackAbove_time n p h a.1
  have := leftOver_time (GM.coin n s a.1) (GM.slackAbove n p h a.1)
  have := minMoney_time (GM.coin n v a.1)
    (Move.leftOver (GM.coin n s a.1) (GM.slackAbove n p h a.1))
  have := fork_time a
  unfold distribute; scalar_time; split <;> omega


theorem decreases_time (n : ℕ) (p : Indices) (l : Listing) (v r : Bank) :
    decreases.time (n,p,l,v,r) ≤ (2736*n+2125)*l.length+(151*n+170)*cells l+310 := by
  have := totals_time n l r
  have := gaps_time n p l v r
  have := build_time distribute n (n,p,v,GM.totals n l r,GM.gaps n p l v r) l
    (755*n+660) (fun _ _ => distribute_time ..)
  unfold decreases; scalar_time
  simp only [Nat.add_mul,Nat.mul_assoc] at *
  omega

theorem changeAt_time (n : ℕ) (v b r : Bank) (i : ℕ) :
    changeAt.time ((n,v,b,r),i) ≤ 453*n+320 := by
  have := coin_time n v i
  have := coin_time n b i
  have := coin_time n r i
  have := subMoney_time (GM.coin n b i) (GM.coin n r i)
  have := addMoney_time (GM.coin n v i) (GM.coin n b i - GM.coin n r i)
  unfold changeAt; scalar_time; omega

theorem refresh_time (n : ℕ) (l : Listing) (v b r : Bank) :
    refresh.time (n,l,v,b,r) ≤ (684*n+535)*l.length+90 := by
  have := numbered_time l
  have := build_time changeAt n (n,v,b,r) (GM.numbered l) (453*n+320)
    (fun _ _ => changeAt_time ..)
  unfold refresh; scalar_time
  simp only [Nat.add_mul,Nat.mul_assoc,GM.numbered,List.length_map] at *
  omega

theorem normalize_time (n : ℕ) (p : Indices) (l : Listing) (v : Bank) (d : ShiftData) :
    normalize.time (n,p,l,v,d) ≤ (6156*n+4785)*l.length+(302*n+340)*cells l+850 := by
  have := decreases_time n p l v d.2
  have := refresh_time n l v d.1 (GM.decreases n p l v d.2)
  unfold normalize; scalar_time
  simp only [Nat.add_mul,Nat.mul_assoc] at *
  omega

theorem movement_time (n : ℕ) (p : Indices) (l : Listing) (u : Answered)
    (hn : u.2.1.1 = n) (le : cells l ≤ l.length) :
    movement.time (n,p,l,u) ≤ 16000*square n*l.length+1100 := by
  have := shifts_time n p l u.2 hn
  have := normalize_time n p l u.1.1 (GM.shifts n p l u.2)
  have := Nat.mul_le_mul_left n le
  have := Nat.mul_le_mul_right l.length (square_le n)
  unfold movement; scalar_time
  simp only [Nat.add_mul,Nat.mul_assoc,Nat.one_mul] at *
  omega

end
end GM.P

