import PfaffianRecognition.MarkCost
import AlgorithmCost

/-!
# Computing the one center and probing its translated grid

The center is stored before performing any of the elimination passes.
No search over perfect matchings is included in the program.
-/
noncomputable section
set_option autoImplicit false
namespace Pfaffian.Cost
open BoundedRank BoundedRank.Algorithm

variable {F : Type} [Field F] [Height F] {n m g H X : ℕ}

abbrev Query (n m g : ℕ) (F : Type) := Graph n m × (Fin g → F)
abbrev Frame (n m g : ℕ) (F : Type) := Query n m g F × Point m F
abbrev Trial (n m g : ℕ) (F : Type) := Frame n m g F × Bits m

def Bounded (H X : ℕ) (w : Frame n m g F) : Prop :=
  VBound H w.1.2 ∧ VBound X w.2

def baseHeight (t : Plan) (n m H : ℕ) := reach t.base m H n

def centerHeight (t : Plan) (n m H : ℕ) :=
  baseHeight t n m H + shiftSize t.system m H + 1

def rankCost (t : Plan) (n m g H : ℕ) :=
  1+(3+stackCost 2 n n m 0+1)+1+iterateCost t.base t.first n n m g 0 H+1

def baseCost (t : Plan) (n m g H : ℕ) :=
  (2+inputCost n m+1)+2+1+rankCost t n m g H+1

def arrayCost (n m X : ℕ) :=
  let b := 2+blocksCost n m+1
  b+tutteCost n m X+1+projectCost 2 n n m 0 (evalHeight m 0 X)+1+1

def atCost (t : Plan) (n m g H X : ℕ) :=
  let D := 6+arrayCost n m X+1
  let Z := D+3+1+WS.saturateCost t.system t.last m g (coreHeight n n 0 (evalHeight m 0 X)) H+1
  2+Z+1+WS.pointAddCost m X (shiftSize t.system m H)+1

def centerCost (t : Plan) (n m g H : ℕ) :=
  1+baseCost t n m g H+1+atCost t n m g H (baseHeight t n m H)+1

def probeCost (n m H X : ℕ) :=
  let move := 7+WS.pointAddCost m X H+1
  9+move+1+testCost n m (X+H+1)+1

def searchCost (L n m g H X : ℕ) :=
  WS.findCost L m g 4 (probeCost n m H X)

theorem base_bound (t : Plan) (G : Graph n m) {v : Fin g → F} (h : VBound H v) :
    VBound (baseHeight t n m H) (basePoint t G v) :=
  iterate_bound t.base t.first (q := assemble 2 (input G) v) h n

theorem center_bound (t : Plan) (G : Graph n m) {v : Fin g → F} (h : VBound H v) :
    VBound (centerHeight t n m H) (center t G v) :=
  add_bound (base_bound t G h) (WS.saturate_height t.system t.last _ h)

theorem array_bound (G : Graph n m) {x : Point m F} (h : VBound X x) :
    VBound (coreHeight n n 0 (evalHeight m 0 X)) (core G x) :=
  project_bound (blocks_bound G) (eval_bound (input_bound G) h)

def certRankPoint (t : Plan) (H : ℕ) :
    Cert F (fun q : Instance n n m g F => InRange 0 H q)
      (fun q => (phase t.base t.first (assemble 2 q.1 q.2))^[n] 0) (rankCost t n m g H) := by
  let q := Cert.id (F := F) (P := fun q : Instance n n m g F => InRange 0 H q)
  let p := q.pair (q.fst.snd.thenDo (certStack 2 0) (fun _ h => h.1.2))
  exact p.thenDo (certIterate t.base t.first 0 H) (fun _ h => ⟨h,stack_bound h.1⟩)

def certBase (t : Plan) (H : ℕ) :
    Cert F (fun q : Query n m g F => VBound H q.2)
      (fun q => basePoint t q.1 q.2) (baseCost t n m g H) := by
  let q := Cert.id (F := F) (P := fun q : Query n m g F => VBound H q.2)
  let a := q.fst.thenDo certInput fun _ _ => trivial
  exact (a.pair q.snd).thenDo (certRankPoint t H) fun _ h => ⟨input_bound _,h⟩

def certCore (X : ℕ) :
    Cert F (fun q : Graph n m × Point m F => VBound X q.2)
      (fun q => core q.1 q.2) (arrayCost n m X) := by
  let q := Cert.id (F := F) (P := fun q : Graph n m × Point m F => VBound X q.2)
  let a := q.fst.thenDo certBlocks fun _ _ => trivial
  let p := (a.pair (certTutte X)).thenDo (certProject 0 (evalHeight m 0 X))
    (fun _ h => ⟨blocks_bound _,eval_bound (input_bound _) h⟩)
  exact p.snd

def certAt (t : Plan) (H X : ℕ) :
    Cert F (fun w : Frame n m g F => Bounded H X w)
      (fun w => centerAt t w.1.1 w.1.2 w.2) (atCost t n m g H X) := by
  let z := Cert.id (F := F) (P := fun w : Frame n m g F => Bounded H X w)
  let a := (z.fst.fst.pair z.snd).thenDo (certCore X) fun _ h => h.2
  let b := (a.pair z.fst.snd).thenDo
    (WS.certSaturate t.system t.last (coreHeight n n 0 (evalHeight m 0 X)) H)
    (fun _ h => ⟨array_bound _ h.2,h.1⟩)
  exact (z.snd.pair b).thenDo (WS.certPointAdd X (shiftSize t.system m H))
    (fun _ h => ⟨h.2,WS.saturate_height t.system t.last _ h.1⟩)

def certCenter (t : Plan) (H : ℕ) :
    Cert F (fun q : Query n m g F => VBound H q.2)
      (fun q => center t q.1 q.2) (centerCost t n m g H) := by
  let z := Cert.id (F := F) (P := fun q : Query n m g F => VBound H q.2)
  exact (z.pair (certBase t H)).thenDo (certAt t H (baseHeight t n m H))
    (fun _ h => ⟨h,base_bound t _ h⟩)

def certProbe (H X : ℕ) :
    Cert F (fun w : Trial n m g F × Point m F => Bounded H X w.1.1 ∧ VBound H w.2)
      (fun w => test w.1.1.1.1 w.1.2 (w.1.1.2+w.2)) (probeCost n m H X) := by
  let z := Cert.id (F := F) (P := fun w : Trial n m g F × Point m F =>
    Bounded H X w.1.1 ∧ VBound H w.2)
  let v := (z.fst.fst.snd.pair z.snd).thenDo (WS.certPointAdd X H)
    (fun _ h => ⟨h.1.2,h.2⟩)
  let q := z.fst.fst.fst.fst.pair z.fst.snd
  exact (q.pair v).thenDo (certTest (X+H+1)) (fun _ h => add_bound h.1.2 h.2)

def certSearch (L H X : ℕ) :
    Cert F (fun u : Trial n m g F => Bounded H X u.1)
      (fun u => search L u.1.1.2 u.1.1.1 u.1.2 u.2) (searchCost L n m g H X) := by
  let z := Cert.id (F := F) (P := fun u : Trial n m g F => Bounded H X u.1)
  exact WS.certFindSmall (p := fun u : Trial n m g F => fun y => test u.1.1.1 u.2 (u.1.2+y))
    (H := H) L z.fst.fst.snd (fun _ h => h.1) (certProbe H X)

end Pfaffian.Cost
