import GMP.Time.Search.Buffer

/-!
# A costed sparse dispatcher

State, queue storage and key types are parameters. The ordered
dispatcher calls the supplied subroutines and the verified selector.
The actual code uses a flag, a day and two endpoints to encode a hit.
Only the semantic observation function mentions the HI return type.
-/

namespace GMP.Search.Ordered

open UMP.HI

abbrev HitMark (V : Type) := Bool × ℕ × V × V
abbrev Marked (Q V : Type) := Q × HitMark V
abbrev Saved (Q K : Type) := Q × Bool × K

/-- Draining produces a buffer together with its current cursor.
Restore commits all read cursor changes. An update applies one active
discovery, merger or hit. -/
structure Device (K Q X V : Type) where
  defaultKey : K
  defaultVertex : V
  drain : Q → Cost.Run (Cost.Cursor X K)
  test : X × K → Cost.Run Bool
  restore : Cost.Cursor X K → Cost.Run Q
  update : Q × K → Cost.Run (Marked Q V)

namespace Device

variable {K Q X V : Type} (M : Device K Q X V)

def miss : HitMark V := (false,0,M.defaultVertex,M.defaultVertex)

def save (z : Cost.Seek.Reply X K) : Cost.Run (Saved Q K) :=
  let q := M.restore z.1
  ((q.1,z.2),q.2)

def fetch (q : Q) : Cost.Run (Saved Q K) :=
  Cost.bind (M.drain q) (fun c =>
    Cost.bind (Cost.Seek.pop M.test M.defaultKey c) M.save)

def consume (t : Saved Q K) : Cost.Run (Marked Q V × Bool) :=
  Cost.branch (Cost.ret t.2.1)
    (fun _ =>
      let out := M.update (t.1,t.2.2)
      ((out.1,out.1.2.1),out.2))
    (fun _ => Cost.ret ((t.1,M.miss),true))

def one (q : Q) := Cost.bind (M.fetch q) M.consume

/-- The index is available for the charged loop but is unused. -/
def body (z : ℕ × ℕ × Marked Q V) : Cost.Run ((ℕ × Marked Q V) × Bool) :=
  let out := M.one z.2.2.1
  (((z.2.1,out.1.1),out.1.2),out.2)

def run (x : ℕ × Q) : Cost.Run (Marked Q V) :=
  let t := Cost.repeatUntil x.1 (fun i z => M.body (i,z)) (x.1,x.2,M.miss)
  (t.1.2,t.2)

def decode (t : Marked Q V) : Result Q V :=
  if t.2.1 then .hit t.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 else .done t.1

def machine : Machine K Q V where
  pop q :=
    let z := (M.fetch q).1
    (if z.2.1 then some z.2.2 else none,z.1)
  act k q := decode (M.update (q,k)).1

variable (F : Type) [Field F] [DecidableEq F]

/-- No unchecked callback can be used to derive the pseudocode
certificate. In particular, the guard is a read-only scalar expression. -/
structure Checked : Prop where
  key : Cost.Scalar F K
  vertex : Cost.Scalar F V
  drain : Cost.Checked F M.drain
  test : Cost.Expr F M.test
  restore : Cost.Checked F M.restore
  update : Cost.Checked F M.update

namespace Checked

variable {M F} (h : M.Checked F)

include h

theorem save : Cost.Checked F M.save := by
  have framed := Cost.Checked.frame (W := Bool × K) h.restore
  have flip := Cost.Checked.input (p := fun z : Cost.Seek.Reply X K => (z.2,z.1))
    .swap framed
  exact Cost.Checked.output flip .swap

theorem fetch : Cost.Checked F M.fetch := by
  apply Cost.Checked.pipe h.drain (q := fun c =>
    Cost.bind (Cost.Seek.pop M.test M.defaultKey c) M.save)
  exact .pipe (Cost.Seek.pop_checked h.key h.test _) h.save

theorem mark : Cost.Scalar F (HitMark V) :=
  .pair .bit (.pair .index (.pair h.vertex h.vertex))

theorem consume : Cost.Checked F M.consume := by
  apply Cost.Checked.branch (b := fun t : Saved Q K => Cost.ret t.2.1)
    (p := fun t =>
      let out := M.update (t.1,t.2.2)
      ((out.1,out.1.2.1),out.2))
    (q := fun t => Cost.ret ((t.1,M.miss),true))
  · exact .value .bit (.fst (.snd .arg))
  · have call := Cost.Checked.input (p := fun t : Saved Q K => (t.1,t.2.2))
      (.split .arg .snd) h.update
    exact .output call (.save .bit (.fst (.snd .arg)))
  exact .value ((Cost.Move.fst.attach h.mark (.lit h.mark M.miss)).attach .bit (.lit .bit true))

theorem one : Cost.Checked F M.one := .pipe h.fetch h.consume

theorem body : Cost.Checked F M.body := by
  have call := Cost.Checked.input
    (p := fun z : ℕ × ℕ × Marked Q V => (z.2.1,z.2.2.1))
    (.comp .snd (.split .arg .fst)) (Cost.Checked.frame h.one)
  exact .output call .unassoc

theorem run : Cost.Checked F M.run := by
  have loopOK := Cost.Checked.repeatUntil (n := fun t : ℕ × Marked Q V => t.1)
    (.fst .arg) h.body
  have raw := Cost.Checked.input (p := fun z : ℕ × Q => (z.1,z.2,M.miss))
    (.split .arg (.save h.mark (.lit h.mark M.miss))) loopOK
  exact .output raw .snd

end Checked

def routine (h : M.Checked F) : Cost.Routine F (ℕ × Q) (Marked Q V) := ⟨M.run,h.run⟩

end Device
end GMP.Search.Ordered
