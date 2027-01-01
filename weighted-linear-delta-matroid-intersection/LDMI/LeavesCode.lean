import LDMI.SumCode

/-! The two copies of a public index, its pendant row, and the
permutation on the adjusted twist. The staircase on dummy positions
uses only comparisons of the component indices and their tags. -/
namespace LDMI.Compile
open Prog Reduction
variable {K W Γ E X Y I J A B : Type} [Field K] [DecidableEq K] [Field W] [LinearOrder W]
  {m : Scale K W} {i j : ℕ}

section
variable [DecidableEq E] [DecidableEq X] (e : Range m E)
  (l : Range m (E ⊕ X)) (v : Range m (Side E X))

def pendant : Prog m 2 450 (fun x : Mat (E ⊕ X) K => Side.pend x) := by
  let T := (Mat (E ⊕ X) K × Side E X) × Side E X
  let z := arg m T
  let L := arg m (T × (E ⊕ X))
  let R := arg m (T × E)
  let LL := arg m ((T × (E ⊕ X)) × (E ⊕ X))
  let LR := arg m ((T × (E ⊕ X)) × E)
  let RL := arg m ((T × E) × (E ⊕ X))
  let main := LL.fst.fst.fst.fst.cell l LL.fst.snd LL.snd
  let pos := (LR.fst.snd.eqI l (LR.snd.left X)).ite (Prog.one m _) (Prog.zero m _)
  let neg := (RL.snd.eqI l (RL.fst.snd.left X)).ite (Prog.one m _).neg (Prog.zero m _)
  let body := z.fst.snd.casesSum (L.fst.snd.casesSum main pos) (R.fst.snd.casesSum neg (Prog.zero m _))
  refine (((body.tab v).tab v).fit _ _).congr fun x => ?_
  funext a b
  cases a <;> cases b <;> rfl

def sidePerm : Prog m 1 350 (fun U : Finset E => (Side.turn U : Side E X → Side E X)) := by
  let T := Finset E × Side E X
  let z := arg m T
  let L := arg m (T × (E ⊕ X))
  let R := arg m (T × E)
  let LL := arg m ((T × (E ⊕ X)) × E)
  let LR := arg m ((T × (E ⊕ X)) × X)
  let left := (LL.snd.mem e LL.fst.fst.fst).ite (LL.snd.right (E ⊕ X)) ((LL.snd.left X).left E)
  let mid := (LR.snd.right E).left E
  let right := (R.snd.mem e R.fst.fst).ite ((R.snd.left X).left E) (R.snd.right (E ⊕ X))
  let body := z.snd.casesSum (L.snd.casesSum left mid) right
  refine ((body.tab v).fit _ _).congr fun U => ?_
  funext x
  rcases x with (_|_)|_ <;> rfl

def side : Prog m 2 1100
    (fun x : Mat (E ⊕ X) K × Finset E => Side.mat x.1 x.2) := by
  let z := arg m (Mat (E ⊕ X) K × Finset E)
  let pair := (z.fst.seq (pendant l v)).pair (z.snd.seq (sidePerm e v))
  exact (pair.seq (reorder v)).fit _ _
end

def lexLess [LinearOrder A] [LinearOrder B] (f : I → A) (g : J → B)
    (p : Test m 0 i (fun z : I × I => f z.1 < f z.2))
    (q : Test m 0 j (fun z : J × J => g z.1 < g z.2)) :
    Test m 0 (i+j+160) (fun z : (I ⊕ J) × (I ⊕ J) =>
      toLex (Sum.map f g z.1) < toLex (Sum.map f g z.2)) := by
  let T := (I ⊕ J) × (I ⊕ J)
  let x := arg m T
  let l := arg m (T × I)
  let r := arg m (T × J)
  let ll := arg m ((T × I) × I)
  let rr := arg m ((T × J) × J)
  let left := l.fst.snd.casesSum ((ll.fst.snd.pair ll.snd).seq p.flag) (lit m _ true)
  let right := r.fst.snd.casesSum (lit m _ false) ((rr.fst.snd.pair rr.snd).seq q.flag)
  let body := x.fst.casesSum left right
  refine body.test.fit 0 (i+j+160) (by decide) (by omega) |>.congr ?_
  rintro ⟨a|a,b|b⟩ <;> simp

def indexLess (m : Scale K W) (n : ℕ) :
    Test m 0 40 (fun z : Fin n × Fin n => z.1 < z.2) := by
  let x := arg m (Fin n × Fin n)
  exact (x.fst.val.ltN x.snd.val).fit _ _

def stairMatrix {x y : ℕ} (v : Range m (Dummies (Fin x) (Fin y))) (Γ : Type) :
    Prog m 2 1300 (fun _ : Γ => dummy K (Fin x) (Fin y)) := by
  let entry := lexLess id id (indexLess m x) (indexLess m y)
  let inner := entry.congr (t := fun z => toLex z.1 < toLex z.2) (fun _ => by simp)
  let cmp := lexLess toLex id inner (indexLess m 1)
  let D := Dummies (Fin x) (Fin y)
  let z := arg m ((Γ × D) × D)
  let l := (z.fst.snd.pair z.snd).observe cmp
  let r := (z.snd.pair z.fst.snd).observe cmp
  let one := Prog.one m ((Γ × D) × D)
  let cell := l.ite one (r.ite one.neg (Prog.zero m _))
  exact ((cell.tab v).tab v).fit _ _

end LDMI.Compile
