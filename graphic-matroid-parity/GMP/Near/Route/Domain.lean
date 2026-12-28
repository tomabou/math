import GMP.Near.Jump.Setup

/-!
# The shared second-coordinate routing graph

A band contains the difference between an aligned ancestor and a
lower vertex. A spine repeats the first unit of a band. A relay
repeats the preceding band through a single layer of the virtual
tree. Both directions therefore use a constant number of ports.
-/

namespace GMP.Near.Route

open GMP.Cluster GMP.Near.Sample GMP.Near.Virtual GMP.Near.Jump

abbrev Frame := (ℕ × ℕ × ℕ) × Store × Tape × Journal × Tape × Array ℕ
abbrev Code := ℕ × ℕ × ℕ × ℕ
abbrev Piece := Search.Geometry.Shape

def Frame.N (x : Frame) := x.1.1
def Frame.D (x : Frame) := x.1.2.1
def Frame.H (x : Frame) := x.1.2.2
def Frame.s (x : Frame) := x.2.1
def Frame.a (x : Frame) := x.2.2.1
def Frame.z (x : Frame) := x.2.2.2.1
def Frame.c (x : Frame) := x.2.2.2.2.1
def Frame.t (x : Frame) := x.2.2.2.2.2

def Frame.dep (x : Frame) (v : ℕ) := depth x.z v
def Frame.id (x : Frame) (v : ℕ) := idAt x.a v
def Frame.down (x : Frame) (v : ℕ) (b : Bool) := child x.c v b
def Frame.par (x : Frame) (v : ℕ) := parent x.z v
def Frame.ancestor (x : Frame) (v k d : ℕ) := up x.t x.D x.a v k d
def Frame.rest (x : Frame) (v k : ℕ) := x.dep v % x.D^k
def Frame.aligned (x : Frame) (v k : ℕ) := x.rest v k = 0

structure Ready (x : Frame) (R K : ℕ) : Prop where
  tree : Binary x.s x.a R x.N K x.H x.z x.c
  jumps : Directory x.s x.a x.z x.D x.t

def full (v : ℕ) : Code := (v,0,0,0)
def term (v : ℕ) (b : Bool) : Code := (v,1,0,b.toNat)
def band (v k d : ℕ) : Code := (v,2,k,d)
def spine (v k d : ℕ) : Code := (v,3,k,d)
def relay (v k d : ℕ) : Code := (v,4,k,d)
def null : Code := full 0

structure Band (x : Frame) (v k d : ℕ) : Prop where
  live : Live x.a v
  scale : k ≤ 36
  low : 0 < d
  high : d ≤ x.D
  aligned : x.aligned v k
  fit : d*x.D^k ≤ x.dep v

structure Relay (x : Frame) (v k d : ℕ) : Prop where
  live : Live x.a v
  scale : k ≤ 36
  low : 2 ≤ d
  high : d ≤ x.D
  pos : 0 < x.rest v k
  fit : (d-1)*x.D^k ≤ x.dep v

inductive Good (x : Frame) : Code → Prop
  | full {v} : Live x.a v → Good x (Route.full v)
  | term {v b} : Live x.a v → x.N < x.id v → Good x (Route.term v b)
  | band {v k d} : Band x v k d → Good x (Route.band v k d)
  | spine {v k d} : Band x v k d → 2 ≤ d → Good x (Route.spine v k d)
  | relay {v k d} : Relay x v k d → Good x (Route.relay v k d)

def Base (x : Frame) (q : Code) :=
  q.2.1 = 1 ∨ q.2.1 = 0 ∧ x.id q.1 ≤ x.N

def stripAt (x : Frame) (v k d : ℕ) := strip x.a (x.ancestor v k d) v

def piece (x : Frame) (q : Code) : Piece :=
  let v := q.1
  let k := q.2.2.1
  let d := q.2.2.2
  if q.2.1 = 0 then whole x.a v else
  if q.2.1 = 1 then terminal x.s x.a x.c v (decide (d = 1)) else
  if q.2.1 = 2 then stripAt x v k d else
  if q.2.1 = 3 then stripAt x v k 1 else
  stripAt x (x.ancestor v k 0) k (d-1)

def zone (x : Frame) (q : Code) := Search.Geometry.region x.s (piece x q)

def weight (x : Frame) (q : Code) :=
  let v := q.1
  let k := q.2.2.1
  let d := q.2.2.2
  let p := x.D^k
  if q.2.1 = 0 then x.H+1-x.dep v else
  if q.2.1 = 1 then x.H-x.dep v else
  x.H+2+k+(if q.2.1 = 2 then 2*(d*p) else
    if q.2.1 = 3 then 2*p+(d-1) else 2*((d-1)*p)+x.rest v k)

def start (x : Frame) (v k d : ℕ) :=
  if x.rest v k = 0 then band v k (d-1) else relay v k d

def finish (x : Frame) (v k d : ℕ) :=
  if x.rest v k = 0 then band v k d else relay v k d

variable {x : Frame} {R K v u k d : ℕ} {q : Code} {b : Bool}

theorem Good.live (h : Good x q) : Live x.a q.1 := by
  cases h with
  | full live | term live _ => exact live
  | band run | spine run _ => exact run.live
  | relay line => exact line.live

theorem Good.positive (h : Good x q) (r : Ready x R K) : 0 < q.1 :=
  r.tree.reg.positive h.live

theorem Ready.not_null (h : Ready x R K) : ¬ Good x null :=
  fun ok => Nat.not_lt_zero _ (ok.positive h)

theorem Ready.base (h : Ready x R K) : 2 ≤ x.D := h.jumps.base

theorem Ready.unit (h : Ready x R K) (k : ℕ) : 0 < x.D^k :=
  Nat.pow_pos h.jumps.positive

theorem Ready.height (h : Ready x R K) (hv : Live x.a v) : x.dep v ≤ x.H :=
  h.tree.depth_bound hv

theorem Ready.earlier (h : Ready x R K) (hv : Live x.a v) (hk : k ≤ 36)
    (hd : d ≤ x.D) (pos : 0 < d) :
    AtDepth x.s x.a x.z v (x.dep v-d*x.D^k) (x.ancestor v k d) :=
  h.jumps.lower hv hk hd pos

theorem Ready.floor (h : Ready x R K) (hv : Live x.a v) (hk : k ≤ 36) :
    AtDepth x.s x.a x.z v (x.dep v/(x.D^k)*x.D^k) (x.ancestor v k 0) :=
  h.jumps.aligned hv hk

theorem Ready.floor_eq (h : Ready x R K) (hv : Live x.a v) (hk : k ≤ 36) :
    x.dep (x.ancestor v k 0) + x.rest v k = x.dep v := by
  have level : x.dep (x.ancestor v k 0) = x.dep v/(x.D^k)*x.D^k := (h.floor hv hk).level
  rw [level,Nat.mul_comm]
  exact Nat.div_add_mod _ _

theorem Band.endpoint (b : Band x v k d) (h : Ready x R K) :
    AtDepth x.s x.a x.z v (x.dep v-d*x.D^k) (x.ancestor v k d) :=
  h.earlier b.live b.scale b.high b.low

theorem Band.first (b : Band x v k d) : Band x v k 1 :=
  ⟨b.live,b.scale,Nat.zero_lt_one,b.low.trans_le b.high,b.aligned,
   (Nat.mul_le_mul_right _ b.low).trans b.fit⟩

theorem Relay.bound (p : Relay x v k d) (h : Ready x R K) :
    (d-1)*x.D^k ≤ x.dep (x.ancestor v k 0) := by
  have level : x.dep (x.ancestor v k 0) = x.dep v/(x.D^k)*x.D^k :=
    (h.floor p.live p.scale).level
  rw [level]
  exact Nat.mul_le_mul_right _ ((Nat.le_div_iff_mul_le (h.unit k)).mpr p.fit)

theorem Relay.origin (p : Relay x v k d) (h : Ready x R K) :
    Band x (x.ancestor v k 0) k (d-1) := by
  have prev := h.floor p.live p.scale
  have level : x.dep (x.ancestor v k 0) = x.dep v/(x.D^k)*x.D^k := prev.level
  have low := p.low
  refine ⟨prev.live,p.scale,by omega,(Nat.sub_le _ _).trans p.high,?_,p.bound h⟩
  rw [Frame.aligned,Frame.rest,level,Nat.mul_mod_left]

end GMP.Near.Route
