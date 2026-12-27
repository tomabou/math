import GeneralMatching.Grouping.Input

/-! 縮約された印の輸送問題への変換費用。 -/
namespace GM.P
open WM WM.Machine WM.Machine.Code
noncomputable section
open Marks

def directedA : Code ℝ (fun x : ℕ × Bits × Peel.Item => GM.directedA x.1 x.2.1 x.2.2) :=
  let a := (arg.fst.pair (arg.snd.fst.pair arg.snd.snd.snd.fst)).seq markedAt
  let b := (arg.fst.pair (arg.snd.fst.pair arg.snd.snd.snd.snd)).seq markedAt
  branch a (b.unary .negB) b

def oriented : Code ℝ (fun x : ℕ × Bits × Indices × Peel.Item =>
    GM.oriented x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  let p := arg.snd.snd.snd
  let a := (arg.fst.pair (arg.snd.fst.pair p.snd.fst)).seq markedAt
  let l := (arg.fst.pair (arg.snd.snd.fst.pair p.snd.fst)).seq locate
  let r := (arg.fst.pair (arg.snd.snd.fst.pair p.snd.snd)).seq locate
  branch a (p.fst.pair (p.snd.fst.pair r)) (p.fst.pair (p.snd.snd.pair l))

def give : Code ℝ (fun x : ℕ × Indices × Reals × ℕ =>
    GM.give x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  arg.snd.snd.snd.pair (((arg.fst.pair (arg.snd.fst.pair arg.snd.snd.snd)).seq locate).pair
    ((arg.fst.pair (arg.snd.snd.fst.pair arg.snd.snd.snd)).seq Trie.P.price))

theorem directedA_time (n : ℕ) (a : Bits) (i : Peel.Item) :
    directedA.time (n,a,i) ≤ 302*n+150 := by
  have := markedAt_time n a i.2.1
  have := markedAt_time n a i.2.2
  unfold directedA; scalar_time; split <;> omega

theorem oriented_time (n : ℕ) (a : Bits) (p : Indices) (i : Peel.Item) :
    oriented.time (n,a,p,i) ≤ 302*n+200 := by
  have := markedAt_time n a i.2.1
  have := locate_time n p i.2.1
  have := locate_time n p i.2.2
  unfold oriented; scalar_time; split <;> omega

theorem give_time (n : ℕ) (p : Indices) (t : Reals) (i : ℕ) :
    give.time (n,p,t,i) ≤ 302*n+160 := by
  have := locate_time n p i
  have := Trie.P.price_time (W:=ℝ) n t i
  unfold give; scalar_time; omega

def side (b : Bool) : Code ℝ (fun x : ℕ × Bits × List ℕ =>
    x.2.2.filter (fun i => if b then GM.markedAt x.1 x.2.1 i else !GM.markedAt x.1 x.2.1 i)) :=
  let f := (arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd)).seq markedAt
  arg.snd.snd.filter (branch (atom (.flag b)) f (f.unary .negB))

def rightD : Code ℝ (fun x : ℕ × Indices × List ℕ × List ℕ =>
    (x.2.2.1.filter fun i => !GM.existsAt x.1 x.2.1 i) ++ x.2.2.2) :=
  (arg.snd.snd.fst.filter
    (((arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd)).seq existsAt).unary .negB)).append arg.snd.snd.snd

def offersD : Code ℝ (fun x : ℕ × Indices × Reals × List ℕ =>
    x.2.2.2.map (GM.give x.1 x.2.1 x.2.2.1)) :=
  arg.snd.snd.snd.map
    ((arg.fst.fst.pair (arg.fst.snd.fst.pair (arg.fst.snd.snd.fst.pair arg.snd))).seq give)

def acrossD : Code ℝ (fun x : ℕ × Bits × Indices × Rows3 =>
    (x.2.2.2.filter (GM.directedA x.1 x.2.1)).map (GM.oriented x.1 x.2.1 x.2.2.1)) :=
  (arg.snd.snd.snd.filter ((arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd)).seq directedA)).map
    ((arg.fst.fst.pair (arg.fst.snd.fst.pair (arg.fst.snd.snd.fst.pair arg.snd))).seq oriented)

abbrev Assembly := ℕ × Bits × Indices × Reals × List ℕ × List ℕ × Rows3

def assemble : Code ℝ (fun x : Assembly =>
    GM.assemble x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2) :=
  let p := arg.snd.snd.fst
  let q := arg.snd.snd.snd.snd
  let v := arg.fst.pair (arg.snd.fst.pair q.fst)
  let b := v.seq (side false)
  (v.seq (side true)).pair
    (((arg.fst.pair (p.pair (b.pair q.snd.fst))).seq rightD).pair
      (((arg.fst.pair (p.pair (arg.snd.snd.snd.fst.pair b))).seq offersD).pair
       ((arg.fst.pair (arg.snd.fst.pair (p.pair q.snd.snd))).seq acrossD)))

def supply : Code ℝ (fun x : ℕ × Bits × Listing × Reals × List ℕ × Rows3 =>
    GM.supply x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) :=
  let q := arg.snd.snd.snd
  let p := (arg.fst.pair arg.snd.snd.fst).seq parents
  (arg.fst.pair (arg.snd.fst.pair (p.pair (q.fst.pair (q.snd.fst.pair
    ((arg.snd.snd.fst.seq numbered).pair q.snd.snd)))))).seq assemble


theorem side_time (b : Bool) (n : ℕ) (a : Bits) (v : List ℕ) :
    (side b).time (n,a,v) ≤ (151*n+150)*v.length+25 := by
  unfold side
  apply le_trans (filter_le _ _ _ (151*n+100) ?_)
  · scalar_time; simp only [Nat.add_mul]; omega
  · intro i _
    have := markedAt_time n a i
    scalar_time; split <;> omega

theorem rightD_time (n : ℕ) (p : Indices) (v m : List ℕ) :
    rightD.time (n,p,v,m) ≤ (151*n+200)*v.length+40 := by
  unfold rightD
  apply le_trans (append_le _ _ _)
  have h := filter_le (W:=ℝ) (Γ:=ℕ × Indices × List ℕ × List ℕ)
    arg.snd.snd.fst (((arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd)).seq existsAt).unary .negB)
    (n,p,v,m) (151*n+100) (fun i _ => by have := existsAt_time n p i; scalar_time; omega)
  have := List.length_filter_le (fun i => !GM.existsAt n p i) v
  scalar_time
  simp only [Nat.add_mul,Nat.mul_assoc,unary,fst,snd,arg,time_seq,time_atom,Op.steps] at h ⊢
  omega

theorem offersD_time (n : ℕ) (p : Indices) (t : Reals) (v : List ℕ) :
    offersD.time (n,p,t,v) ≤ (302*n+270)*v.length+25 := by
  unfold offersD
  apply le_trans (map_le _ _ _ (302*n+215) ?_)
  · scalar_time; simp only [Nat.add_mul]; omega
  · intro i _
    have := give_time n p t i
    scalar_time; omega

theorem acrossD_time (n : ℕ) (a : Bits) (p : Indices) (w : Rows3) :
    acrossD.time (n,a,p,w) ≤ (604*n+600)*w.length+50 := by
  unfold acrossD
  apply le_trans (map_le _ _ _ (302*n+250) ?_)
  · have h := filter_le (W:=ℝ) (Γ:=ℕ × Bits × Indices × Rows3)
      arg.snd.snd.snd ((arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd)).seq directedA)
      (n,a,p,w) (302*n+200) (fun i _ => by have := directedA_time n a i; scalar_time; omega)
    have le := List.length_filter_le (fun i => GM.directedA n a i) w
    have := Nat.mul_le_mul_left (302*n) le
    simp only [Nat.add_mul,Nat.mul_assoc,fst,snd,arg,time_seq,time_atom,Op.steps] at *
    omega
  · intro i _
    have := oriented_time n a p i
    scalar_time; omega

theorem assemble_time (n : ℕ) (a : Bits) (p : Indices) (t : Reals) (v m : List ℕ) (w : Rows3) :
    assemble.time (n,a,p,t,v,m,w) ≤
      (906*n+1000)*v.length + (604*n+600)*w.length+360 := by
  let b := v.filter fun i => !GM.markedAt n a i
  have h1 := side_time true n a v
  have h2 := side_time false n a v
  have le : b.length ≤ v.length := List.length_filter_le ..
  have h3 := (rightD_time n p b m).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _)
  have h4 := (offersD_time n p t b).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _)
  have h5 := acrossD_time n a p w
  unfold assemble
  scalar_time
  simp only [Nat.add_mul,Nat.mul_assoc,b,if_false,Bool.false_eq_true] at *
  omega

theorem supply_time (n : ℕ) (a : Bits) (r : Listing) (t : Reals) (v : List ℕ) (w : Rows3) :
    supply.time (n,a,r,t,v,w) ≤
      (906*n+1000)*(v.length+w.length+r.length+cells r)+530 := by
  have := assemble_time n a (GM.parents n r) t v (GM.numbered r) w
  have := parents_time n r
  have := numbered_time r
  unfold supply
  scalar_time
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *
  omega

end
end GM.P

