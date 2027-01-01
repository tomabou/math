import LDMI.Grid

/-! Input and output masks, including twists on private coordinates.
The success tag is left untouched when the optimal public set is empty. -/
open Finset
open scoped symmDiff
namespace LDMI.Compile
open Prog Reduction
variable {K W E X Y B : Type} [Field K] [DecidableEq K] [Field W] [LinearOrder W]
  {m : Scale K W} [DecidableEq E] [LinearOrder X] [LinearOrder Y] [DecidableEq B]
  [Fintype E] [Fintype X] [Fintype Y] [Fintype B]
  (v : Grid m E X Y B)
set_option synthInstance.maxSize 1200

def positiveMask : Prog m 1 115 (fun I : Input E X Y K W => I.pos) := by
  let e := arg m (Input E X Y K W × E)
  let hit := (nil m _).ltW (e.fst.weight.get v.pub e.snd)
  exact (hit.collect v.pub).fit _ _

def leftTwist : Prog m 1 440 (fun I : Input E X Y K W => I.ul) := by
  let z := arg m (Input E X Y K W)
  exact ((z.tl.toLeft v.pub v.l).symm v.pub (positiveMask v)).fit _ _

def rightTwist : Prog m 1 440 (fun I : Input E X Y K W => I.ur) := by
  let z := arg m (Input E X Y K W)
  exact ((z.tr.toLeft v.pub v.r).symm v.pub (positiveMask v)).fit _ _

def extraMask : Prog m 1 1300 (fun I : Input E X Y K W => extras I) := by
  let Γ := Input E X Y K W
  let a := (leftTwist v).card v.pub
  let b := (rightTwist v).card v.pub
  let odd := (a.parity.eqN b.parity).neg
  refine ((odd.ite (Prog.full v.extra Γ) (Prog.empty v.extra Γ)).fit _ _).congr fun I => ?_
  unfold extras
  apply if_congr _ rfl rfl
  omega

def compulsory : Prog m 1 3700 (fun I : Input E X Y K W => required (B ⊕ B) I) := by
  let Γ := Input E X Y K W
  let left := (Prog.empty v.l Γ).disj (leftTwist v) v.l v.pub v.sx
  let right := (Prog.empty v.r Γ).disj (rightTwist v) v.r v.pub v.sy
  let aux := (Prog.empty v.privateIx Γ).disj (extraMask v) v.privateIx v.extra v.dummy
  let pair := left.disj right v.sx v.sy v.sides
  let used := pair.disj aux v.sides v.dummy v.main
  let mask := used.disj (Prog.empty v.aux Γ) v.main v.aux v.all
  refine (mask.fit _ _).congr fun I => ?_
  have empty_disjSum_empty {A B : Type} : (∅ : Finset A).disjSum (∅ : Finset B) = ∅ := disjSum_eq_empty.mpr ⟨rfl,rfl⟩
  simp only [required,Side.pick,empty_disjSum_empty]

def actual (Γ : Type) : Prog m 1 1700
    (fun _ : Γ => selected (B ⊕ B) ((univ,univ,univ) : Triple E X Y)) := by
  let e := Prog.full v.pub Γ
  let x := Prog.full v.fst Γ
  let y := Prog.full v.snd Γ
  let tag := Prog.empty v.pub Γ
  let l := (e.disj x v.pub v.fst v.l).disj tag v.l v.pub v.sx
  let r := (e.disj y v.pub v.snd v.r).disj tag v.r v.pub v.sy
  let d := (x.disj y v.fst v.snd v.privateIx).disj (Prog.empty v.extra Γ) v.privateIx v.extra v.dummy
  let a := (l.disj r v.sx v.sy v.sides).disj d v.sides v.dummy v.main
  exact (a.disj (Prog.empty v.aux Γ) v.main v.aux v.all).fit _ _

def slotsMask (Γ : Type) : Prog m 1 480
    (fun _ : Γ => reserve E X Y B) := by
  let w := (Prog.full v.slot Γ).disj (Prog.empty v.slot Γ) v.slot v.slot v.copy
  let b := w.disj (Prog.empty v.copy Γ) v.copy v.copy v.aux
  exact ((Prog.empty v.main Γ).disj b v.main v.aux v.all).fit _ _

def decode : Prog m 1 900 (fun G : Finset (Arena E X Y B) => Reduction.recover G) := by
  let z := arg m (Finset (Arena E X Y B))
  let masks := (z.toLeft v.main v.all).toLeft v.sides v.main
  let l := (masks.toLeft v.sx v.sides).toLeft v.l v.sx
  let r := (masks.toRight v.sy v.sides).toLeft v.r v.sy
  exact ((l.toLeft v.pub v.l).pair ((l.toRight v.fst v.l).pair (r.toRight v.snd v.r))).fit _ _

def undo : Prog m 1 1200
    (fun x : Input E X Y K W × Triple E X Y => x.1.toggle x.2) := by
  let z := arg m (Input E X Y K W × Triple E X Y)
  let a := z.snd.fst.symm v.pub (z.fst.seq (positiveMask v))
  let b := z.snd.snd.fst.symm v.fst (z.fst.tl.toRight v.fst v.l)
  let c := z.snd.snd.snd.symm v.snd (z.fst.tr.toRight v.snd v.r)
  exact (a.pair (b.pair c)).fit _ _

def answer : Prog m 1 2300
    (fun x : Input E X Y K W × Option (Finset (Arena E X Y B)) =>
      Reduction.answer (B ⊕ B) x.1 x.2) := by
  let T := Input E X Y K W × Option (Finset (Arena E X Y B))
  let e := arg m (T × Finset (Arena E X Y B))
  let one := (e.fst.fst.pair (e.snd.seq (decode v))).seq (undo v)
  exact ((arg m T).snd.mapOpt one).fit _ _

end LDMI.Compile
