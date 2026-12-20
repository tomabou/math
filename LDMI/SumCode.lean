import LDMI.SolveCode

/-! Tagged index arithmetic for the reduction. A disjoint sum of masks
is materialised by a scan. In particular the constructor for an index
tag does not concatenate arrays or perform vector arithmetic. -/
namespace LDMI
open Finset Prog
variable {K W Γ A B I J : Type} [Field K] [DecidableEq K] [Field W] [LinearOrder W]
  {m : Scale K W} {a b i j : ℕ}

namespace Prog
def either {f : I → A} {g : J → A} (p : Prog m a i f) (q : Prog m b j g) :
    Prog m (max a b) (i+j+16) (fun x : I ⊕ J => x.elim f g) := by
  let x := arg m (I ⊕ J)
  let left := (last m (I ⊕ J) I).seq p
  let right := (last m (I ⊕ J) J).seq q
  exact (x.casesSum left right).fit _ _ (by omega) (by omega)

def mapSum {f : I → A} {g : J → B} (p : Prog m a i f) (q : Prog m b j g) :
    Prog m (max a b) (i+j+26) (fun x : I ⊕ J => Sum.map f g x) :=
  (((p.left B).either (q.right A)).fit _ _ le_rfl (by omega)).congr
    (fun x => by cases x <;> rfl)

def swap (m : Scale K W) (I J : Type) :
    Prog m 0 32 (fun x : I ⊕ J => x.swap) :=
  (((arg m I).right J).either ((arg m J).left I)).congr (fun x => by cases x <;> rfl)

variable [DecidableEq I] [DecidableEq J]
def toLeft {S : Γ → Finset (I ⊕ J)} (p : Prog m a i S)
    (u : Range m I) (w : Range m (I ⊕ J)) :
    Prog m (max a 1) (i+50) (fun x => (S x).toLeft) := by
  let T := Finset (I ⊕ J)
  let bit := ((last m T I).left J).mem w (ctx m T I)
  let q := bit.mask u (S := fun x => x.toLeft) (fun _ _ => by simp)
  exact (p.seq q).fit _ _ (by omega) (by omega)

def toRight {S : Γ → Finset (I ⊕ J)} (p : Prog m a i S)
    (v : Range m J) (w : Range m (I ⊕ J)) :
    Prog m (max a 1) (i+50) (fun x => (S x).toRight) := by
  let T := Finset (I ⊕ J)
  let bit := ((last m T J).right I).mem w (ctx m T J)
  let q := bit.mask v (S := fun x => x.toRight) (fun _ _ => by simp)
  exact (p.seq q).fit _ _ (by omega) (by omega)

def combineMasks (u : Range m I) (v : Range m J) (w : Range m (I ⊕ J)) :
    Prog m 1 120 (fun x : Finset I × Finset J => x.1.disjSum x.2) := by
  let T := (Finset I × Finset J) × (I ⊕ J)
  let l := (last m T I).mem u (ctx m T I).fst.fst
  let r := (last m T J).mem v (ctx m T J).fst.snd
  let bit := (arg m T).snd.casesSum l.flag r.flag
  refine (bit.test.mask w (S := fun x => x.1.disjSum x.2) ?_).fit _ _
  intro x y
  cases y <;> simp

def disj {S : Γ → Finset I} {T : Γ → Finset J} (p : Prog m a i S) (q : Prog m b j T)
    (u : Range m I) (v : Range m J) (w : Range m (I ⊕ J)) :
    Prog m (max (max a b) 1) (i+j+124) (fun x => (S x).disjSum (T x)) :=
  ((p.pair q).seq (combineMasks u v w)).fit _ _ le_rfl (by omega)
end Prog

namespace Compile

def blockSum (u : Range m I) (v : Range m J) (w : Range m (I ⊕ J)) :
    Prog m 2 400 (fun x : Mat I K × Mat J K => blocks x.1 x.2) := by
  let T := Mat I K × Mat J K
  let E := (T × (I ⊕ J)) × (I ⊕ J)
  let z := arg m E
  let l := arg m (E × I)
  let r := arg m (E × J)
  let ll := arg m ((E × I) × I)
  let rr := arg m ((E × J) × J)
  let oldL := ll.fst.fst.fst.fst.fst.cell u ll.fst.snd ll.snd
  let oldR := rr.fst.fst.fst.fst.snd.cell v rr.fst.snd rr.snd
  let left := l.fst.snd.casesSum oldL (Prog.zero m _)
  let right := r.fst.snd.casesSum (Prog.zero m _) oldR
  let cell := z.fst.snd.casesSum left right
  refine (((cell.tab w).tab w).fit _ _).congr fun x => ?_
  funext l r
  cases l <;> cases r <;> rfl

end Compile
end LDMI
