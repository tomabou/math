import GeneralMatching.Data.Traversal

/-! 各走査を一要素の構築・参照に展開する。 -/
namespace GM.P
open WM WM.Machine WM.Machine.Code
noncomputable section

def rootIds : Code ℝ (fun x : ℕ × Indices × Listing => GM.rootIds x.1 x.2.1 x.2.2) :=
  (arg.snd.snd.seq numbered).filter
    (((arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd)).seq existsAt).unary .negB)

def fork : Code ℝ GM.fork := (arg.snd.unary .head?).unary .present
def branchIds : Code ℝ GM.branchIds := (arg.filter (arg.snd.seq fork)).seq numbered

def topStep : Code ℝ (fun x : (ℕ × Indices) × Indices × Named =>
    GM.topStep x.1.1 x.1.2 x.2.1 x.2.2) :=
  let a := arg.fst.fst.pair (arg.fst.snd.pair arg.snd.snd.fst)
  branch (a.seq existsAt)
    ((arg.fst.fst.pair (arg.snd.fst.pair (a.seq locate))).seq locate) arg.snd.snd.fst

def heightStep : Code ℝ (fun x : (ℕ × Indices × Bank) × Bank × Named =>
    GM.heightStep x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) :=
  let a := arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd.snd.fst)
  let s := branch (a.seq existsAt)
    ((arg.fst.fst.pair (arg.snd.fst.pair (a.seq locate))).seq coin) nilMoney
  let y := (arg.fst.fst.pair (arg.fst.snd.snd.pair arg.snd.snd.fst)).seq coin
  (s.pair y).seq addMoney

def childSum : Code ℝ (fun x : ℕ × Bank × Ports => GM.childSum x.1 x.2.1 x.2.2) :=
  (backward arg.snd.snd nilMoney
    ((((arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd.snd.fst)).seq coin).pair
      arg.snd.fst).seq addMoney)).castFun (by
        intro x
        unfold GM.childSum verts
        induction x.2.2 with
        | nil => simp
        | cons e l ih => simp [ih])

def totalStep : Code ℝ (fun x : (ℕ × Bank) × Bank × Named =>
    GM.totalStep x.1.1 x.1.2 x.2.1 x.2.2) :=
  let y := (arg.fst.fst.pair (arg.fst.snd.pair arg.snd.snd.fst)).seq coin
  let s := (arg.fst.fst.pair (arg.snd.fst.pair arg.snd.snd.snd)).seq childSum
  (y.pair s).seq addMoney

def tops : Code ℝ (fun x : ℕ × Indices × Listing => GM.tops x.1 x.2.1 x.2.2) :=
  (arg.fst.pair (arg.snd.snd.pair (arg.fst.pair arg.snd.fst))).seq (forward topStep)

def heights : Code ℝ (fun x : ℕ × Indices × Listing × Bank =>
    GM.heights x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  (arg.fst.pair (arg.snd.snd.fst.pair
    (arg.fst.pair (arg.snd.fst.pair arg.snd.snd.snd)))).seq (forward heightStep)

def totals : Code ℝ (fun x : ℕ × Listing × Bank => GM.totals x.1 x.2.1 x.2.2) :=
  (arg.fst.pair (arg.snd.fst.pair (arg.fst.pair arg.snd.snd))).seq (reversePass totalStep)

theorem fork_time (a : Named) : fork.time a ≤ 8 := by unfold fork; scalar_time; omega

theorem rootIds_time (n : ℕ) (p : Indices) (l : Listing) :
    rootIds.time (n,p,l) ≤ (151*n+220)*l.length+35 := by
  have := numbered_time l
  unfold rootIds
  apply le_trans (filter_le _ _ _ (151*n+100) ?_)
  · scalar_time
    rw [show (GM.numbered l).length = l.length by simp [GM.numbered]]
    simp only [Nat.add_mul]; omega
  · intro i _
    have := existsAt_time n p i
    scalar_time; omega

theorem branchIds_time (l : Listing) : branchIds.time l ≤ 130*l.length+25 := by
  have h := (numbered_time (l.filter fun a => GM.fork a)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (List.length_filter_le ..)) _)
  have f := filter_le (Γ:=Listing) (W:=ℝ) arg (arg.snd.seq fork) l 15
    (fun i _ => by have := fork_time i; scalar_time; omega)
  unfold branchIds; rw [time_seq]
  simp only [arg,time_atom,Op.steps] at *
  omega

theorem topStep_time (n : ℕ) (p t : Indices) (a : Named) :
    topStep.time ((n,p),t,a) ≤ 453*n+250 := by
  unfold topStep; scalar_time
  have := existsAt_time n p a.1
  have := locate_time n p a.1
  have := locate_time n t (GM.locate n p a.1)
  split <;> omega


theorem heightStep_time (n : ℕ) (p : Indices) (w t : Bank) (a : Named) :
    heightStep.time ((n,p,w),t,a) ≤ 604*n+370 := by
  have := existsAt_time n p a.1
  have := locate_time n p a.1
  have := coin_time n t (GM.locate n p a.1)
  have := coin_time n w a.1
  have := nilMoney_time ((n,p,w),t,a)
  have := addMoney_time (if GM.existsAt n p a.1 then GM.coin n t (GM.locate n p a.1) else 0)
    (GM.coin n w a.1)
  unfold heightStep; scalar_time
  split_ifs at * <;> omega

theorem childSum_time (n : ℕ) (t : Bank) (l : Ports) :
    childSum.time (n,t,l) ≤ (151*n+170)*l.length+20 := by
  unfold childSum; rw [time_castFun]
  apply le_trans (backward_le _ _ _ _ (151*n+130) ?_)
  · have := nilMoney_time (n,t,l)
    scalar_time; simp only [Nat.add_mul]; omega
  · intro a _ y
    have := coin_time n t a.1
    have := addMoney_time (GM.coin n t a.1) y
    scalar_time; omega

theorem totalStep_time (n : ℕ) (w t : Bank) (a : Named) :
    totalStep.time ((n,w),t,a) ≤ (151*n+170)*a.2.length+(151*n+185) := by
  have := coin_time n w a.1
  have := childSum_time n t a.2
  have := addMoney_time (GM.coin n w a.1) (GM.childSum n t a.2)
  unfold totalStep; scalar_time; omega

theorem tops_time (n : ℕ) (p : Indices) (l : Listing) :
    tops.time (n,p,l) ≤ (684*n+410)*l.length+35 := by
  have := forward_time topStep n l (n,p) (453*n+250) (fun a _ t => topStep_time n p t a)
  unfold tops; scalar_time; simp only [Nat.add_mul,Nat.mul_assoc] at *; omega

theorem heights_time (n : ℕ) (p : Indices) (l : Listing) (w : Bank) :
    heights.time (n,p,l,w) ≤ (835*n+530)*l.length+50 := by
  have := forward_time heightStep n l (n,p,w) (604*n+370)
    (fun a _ t => heightStep_time n p w t a)
  unfold heights; scalar_time; simp only [Nat.add_mul,Nat.mul_assoc] at *; omega

theorem totals_time (n : ℕ) (l : Listing) (w : Bank) :
    totals.time (n,l,w) ≤ (382*n+365)*l.length+(151*n+170)*cells l+40 := by
  have := reverse_time totalStep n l (n,w) (151*n+170) (151*n+185)
    (fun a _ t => totalStep_time n w t a)
  unfold totals; scalar_time; simp only [Nat.add_mul,Nat.mul_assoc] at *; omega

end
end GM.P

