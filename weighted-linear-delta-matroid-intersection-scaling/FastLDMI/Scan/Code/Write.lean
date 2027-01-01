import FastLDMI.Scan.Code.Contact
import FastLDMI.Scan.Resolve

/-!
# Building every state transition from scalar operations

Writing an array is a loop over all indices. This deliberately avoids
constant-time updates to a persistent table.
-/
open LDMI
namespace FastLDMI.Scan.Machine.Code
open Star
variable {V K A : Type} [DecidableEq V] [Field K] [DecidableEq K]
  {d : Axis V} {n m r z : ℕ} {s : A → State V K} {i j : A → V} {e : A → Data V K}

def makeInit (d : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Code d K (256*(d.len+1)) (fun x : Data V K => initial x) := by
  let p := input d K (Data V K)
  let k := right d K (Data V K) V
  let x := (p.first V).use .row
  let zero := atom (d := d) (K := K) (A := Data V K) .init
  let t := record (p.use .hub) (tab (.atom (.kind .off))) (tab (zero.first V)) (tab k)
    (tab (.atom .zero)) (tab (x.atIdx k).nz) (tab (.atom .no)) (zero.use .inc)
  refine cap (asFunction t ?_) ?_
  · intro y
    simp [initial,id]; rfl
  · norm_num [Atom.time]; omega

def merge (p : Code d K n s) (q : Code d K m i) (t : Code d K r j) :=
  let a := (p.tag q).first V
  let b := (p.tag t).first V
  let k := right d K A V
  let z := p.first V
  let old := z.tag k
  let tag := tab (branch (old.index a) b old)
  let kind := tab (branch (k.index b) (.atom (.kind .full)) ((z.use .kinds).atIdx k))
  specify (fun x => (s x).join ((s x).tag (i x)) ((s x).tag (j x)))
    (record tag kind (p.use .stamps) (p.use .sides) (p.use .coefficients)
      (p.use .flags) (p.use .parents) (p.use .clock)) fun x => by
      simp [State.join]

def wake (p : Code d K n e) (q : Code d K m s) (x : Code d K r i) :=
  let h := p.hub x
  let b := branch (q.seen h) h x
  let k := right d K A V
  let z := q.first V
  let tags := tab (branch (((p.first V).hub k).index (h.first V))
    (b.first V) (z.tag k))
  let newKind := branch (q.seen h) (.atom (.kind .full)) (.atom (.kind .pin))
  let kinds := tab (branch (k.index (b.first V)) (newKind.first V) ((z.use .kinds).atIdx k))
  specify (fun y => (s y).wake (e y) (i y))
    (record tags kinds (q.use .stamps) (q.use .sides) (q.use .coefficients)
      (q.use .flags) (q.use .parents) (q.use .clock)) fun y => by simp [State.wake]

variable [Fintype V]

def commit (p : Code d K n e) (q : Code d K m s) (x : Code d K r i) :=
  let k := right d K A V
  let a := x.first V
  let eq := k.index a
  let z := q.first V
  let time := (q.use .clock).use .inc
  let stamps := tab (branch eq (time.first V) (z.stamp k))
  let sides := tab (branch eq (z.tag a) (z.side k))
  let coeffs := tab (branch eq (ratio (p.first V) z a) (z.coeff k))
  let fresh := (trialCell (p.first V) z a k).nz
  let flags := tab ((z.seen k).disj fresh)
  let keep := (z.seen k).disj fresh.negate
  let parents := tab (branch keep ((z.use .parents).atIdx k) (a.use .yes))
  specify (fun y => (s y).commit (e y) (i y))
    (record (q.use .tags) (q.use .kinds) stamps sides coeffs flags parents time)
    fun y => by simp [State.commit,State.ratio,State.parent]

def up (p : Code d K n s) (x : Code d K m i) :=
  merge p x ((p.parent x).getD x)

def resolve {a : A → Option V} (p : Code d K n s) (x : Code d K m i) (y : Code d K r a) :=
  let j := y.getD x
  let f := p.born x
  let g := p.born j
  let a₁ := up p x
  let a₂ := up p j
  let t := branch ((p.rank y).less f) a₁
    (branch (g.less f) a₁ (branch (f.less g) a₂ (merge p j x)))
  specify (fun u => (s u).resolve (i u) (a u)) t
    fun u => by simp [State.resolve,State.up,State.born,State.parent,State.merge]

end FastLDMI.Scan.Machine.Code
