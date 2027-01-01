import FastLDMI.Scan.Code.Contact
import FastLDMI.Scan.Iterate

/-!
# Compiling the three position scans

Each minimum is computed by a sequential scan with one comparison at a
time. Both the current best index and its time are scalar quantities.
-/
open LDMI
open scoped Classical
namespace FastLDMI.Scan.Machine.Code
open Star
noncomputable section
variable {V K A : Type} [DecidableEq V] [Field K] [DecidableEq K]
  {d : Axis V} {n m r z y : ℕ} {s : A → State V K} {i : A → V} {e : A → Data V K}
  {a : A → Option V} {b : A → Option (Option V)}

def choose {P : A → V → Prop} {g : A × V → Bool}
    (c : Code d K n g) (ok : ∀ x, g x = true ↔ P x.1 x.2) :=
  let prev := right d K (A × V) (Option V)
  let idx := ((right d K A V).first (Option V)).use .yes
  let next := branch (c.first (Option V)) idx prev
  specify (fun x => State.choose d (P x)) (fold (.atom .no) next) fun x => by
    change List.foldl (fun u i => if g (x,i) then some i else u) _ _ = _
    simp only [State.choose,ok]

def findWake (q : Code d K m s) :=
  let p := q.first V
  let j := right d K A V
  let test := ((p.mode j).use (.isKind .off)).conj (p.seen j)
  choose (P := fun x => (s x).starts) test fun x => by simp [State.starts,State.mode]

def findTrial (p : Code d K n e) (q : Code d K m s) :=
  let z := q.first V
  let j := right d K A V
  let k := z.mode j
  let pin := (k.use (.isKind .pin)).conj (((p.first V).hub j).index j)
  let full := (k.use (.isKind .full)).conj ((z.tag j).neq j)
  let test := (z.stamp j).pos.negate.conj (pin.disj full)
  choose (P := fun x => (s x).waits (e x)) test fun x => by
    simp [State.waits,State.free,State.mode]

variable [Fintype V]

def consider (p : Code d K n e) (q : Code d K m s) (x : Code d K r i)
    (v : Code d K y b) (u : Code d K z a) :=
  let acc := right d K A (Option V)
  let t := ((q.rank u).first (Option V)).less ((q.first (Option V)).rank acc)
  let replace := branch t ((u.use .yes).first (Option V)) (acc.use .yes)
  let best := option v (u.use .yes) replace
  let w := branch (clash p q x u) best v
  specify (fun k => (s k).consider (e k) (i k) (b k) (a k)) w fun k => by
    cases h : a k <;> cases g : b k <;>
      simp [State.consider,State.clash,State.known,State.outside,h,g]

def findCollision (p : Code d K n e) (q : Code d K m s) (x : Code d K r i) :=
  let first := consider p q x (.atom .no) (.atom .no)
  let acc := right d K (A × V) (Option (Option V))
  let j := ((right d K A V).first (Option (Option V))).use .yes
  let next := consider ((p.first V).first _) ((q.first V).first _) ((x.first V).first _) acc j
  specify (fun k => (s k).collision (e k) (i k) d) (fold first next) fun _ => rfl

end
end FastLDMI.Scan.Machine.Code
