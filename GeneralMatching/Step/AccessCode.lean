import GeneralMatching.Step.Access

/-! 試行準備の実行費用。 -/
namespace GM.P
open WM WM.Machine WM.Machine.Code
noncomputable section
open Move

def childMarks : Code ℝ (fun x : ℕ × Reals × Ports => GM.childMarks x.1 x.2.1 x.2.2) :=
  (backward arg.snd.snd (atom .zero)
    (((arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd.snd.fst)).seq Trie.P.price).binary
      arg.snd.fst .plus)).castFun (by
        intro x
        unfold GM.childMarks verts
        induction x.2.2 with
        | nil => simp
        | cons e l ih => simp [ih])

def strength : Code ℝ (fun x : (ℕ × Bits × Reals) × Named =>
    GM.strength x.1.1 x.1.2.1 x.1.2.2 x.2) :=
  let a := (arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd.fst)).seq markedAt
  let d := (arg.fst.fst.pair (arg.fst.snd.snd.pair arg.snd.fst)).seq Trie.P.price
  let b := (arg.fst.fst.pair (arg.fst.snd.snd.pair arg.snd.snd)).seq childMarks
  arg.snd.fst.pair (branch a (b.binary (atom .one) .plus)
    (branch (d.binary (atom .zero) .le) (atom .one) d))

def weights : Code ℝ (fun x : ℕ × Stage => GM.weights x.1 x.2) :=
  (arg.fst.pair ((arg.fst.pair (arg.snd.snd.snd.fst.pair arg.snd.snd.snd.snd.snd.fst)).pair
    arg.snd.fst)).seq (build strength)

def access : Code ℝ (fun x : ℕ × Stage => GM.access x.1 x.2) :=
  let p := (arg.fst.pair arg.snd.fst).seq parents
  let h := arg.fst.pair (p.pair arg.snd.fst)
  p.pair ((h.seq tops).pair (weights.pair (h.seq rootIds)))

def varId : Code ℝ Move.varId := (nat 2).binary arg .mulI
def auxId : Code ℝ Move.auxId := varId.binary (atom .oneI) .plusI
def priorId : Code ℝ (fun x : ℕ × Indices × ℕ => GM.priorId x.1 x.2.1 x.2.2) :=
  branch existsAt (locate.seq varId) (arg.snd.snd.seq auxId)

theorem childMarks_time (n : ℕ) (t : Reals) (l : Ports) :
    childMarks.time (n,t,l) ≤ (151*n+120)*l.length+20 := by
  unfold childMarks; rw [time_castFun]
  apply le_trans (backward_le _ _ _ _ (151*n+90) ?_)
  · scalar_time; simp only [Nat.add_mul]; omega
  · intro a _ y
    have := Trie.P.price_time (W:=ℝ) n t a.1
    scalar_time; omega

theorem strength_time (n : ℕ) (a : Bits) (t : Reals) (v : Named) :
    strength.time ((n,a,t),v) ≤ (151*n+120)*v.2.length+(453*n+280) := by
  have := Trie.P.price_time (W:=ℝ) n t v.1
  have := markedAt_time n a v.1
  have := childMarks_time n t v.2
  unfold strength; scalar_time; split_ifs <;> omega

theorem weights_time (n : ℕ) (u : Stage) :
    weights.time (n,u) ≤ (684*n+445)*u.1.length+(151*n+120)*cells u.1+85 := by
  have := build_pay strength n (n,u.2.2.1,u.2.2.2.2.1) u.1 (151*n+120) (453*n+280)
    (fun _ _ => strength_time _ _ _ _)
  unfold weights; scalar_time; simp only [Nat.add_mul,Nat.mul_assoc] at *; omega

theorem access_time (n : ℕ) (u : Stage) :
    access.time (n,u) ≤ (1520*n+1350)*u.1.length+(844*n+780)*cells u.1+340 := by
  have := parents_time n u.1
  have := tops_time n (GM.parents n u.1) u.1
  have := weights_time n u
  have := rootIds_time n (GM.parents n u.1) u.1
  unfold access; scalar_time; simp only [Nat.add_mul,Nat.mul_assoc] at *; omega

theorem varId_time (i : ℕ) : varId.time i ≤ 20 := by
  unfold varId; scalar_time; simp only [nat_time]; omega

theorem auxId_time (i : ℕ) : auxId.time i ≤ 25 := by
  have := varId_time i
  unfold auxId; scalar_time; omega

theorem priorId_time (n : ℕ) (p : Indices) (i : ℕ) :
    priorId.time (n,p,i) ≤ 302*n+150 := by
  have := existsAt_time n p i
  have := locate_time n p i
  have := varId_time (GM.locate n p i)
  have := auxId_time i
  unfold priorId; scalar_time; split <;> omega

end
end GM.P

