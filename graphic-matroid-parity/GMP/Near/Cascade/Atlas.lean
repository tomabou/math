import GMP.Near.Cascade.Inverse
import GMP.Near.Route.Domain

/-!
# Per-owner catalogs without offline probes

Each live slot has one entry and one exit. The owner's range is
therefore bounded by twice the physical number of clusters, even
when the original input has arbitrarily many repeated points.
-/

namespace GMP.Near.Cascade

open GMP.Cluster GMP.Cost GMP.Near.Radix GMP.Near.Sample GMP.Near.Virtual GMP.Near.Route
open GMP.Near.Fixed GMP.Reduction.ArrayCode

abbrev Source := (ℕ × ℕ × ℕ) × Store × Tape
abbrev Atlas := Array ℕ × Array ℕ

def task (x : Frame) (R K : ℕ) : Source := ((R,K,x.H),x.s,x.a)

def cuts (y : Source) :=
  Cost.bind (alloc 0 ((0,0) : Token)) fun q => Virtual.order (y.1,y.2.1,y.2.2,q)

def build := stage cuts (fun z => inverse z.2)

def start (d : Atlas) (r : ℕ) := inverseAt d.2 (enter (r+1))
def stop (d : Atlas) (r : ℕ) := inverseAt d.2 (leave (r+1))+1
def length (d : Atlas) (r : ℕ) := stop d r-start d r

def event (d : Atlas) (r i : ℕ) := load d.1 (start d r+i)

def coordinate (x : Frame) (e : ℕ) :=
  let node := node x.s (x.id (e/2))
  if e%2 = 0 then 2*node.first-1 else 2*node.past-2

def top (x : Frame) (e : ℕ) := if e%2 = 0 then e/2 else x.par (e/2)

def key (x : Frame) (d : Atlas) (r i : ℕ) := coordinate x (event d r i)

def report (x : Frame) (d : Atlas) (r p : ℕ) :=
  if p = 0 then 0 else top x (event d r (p-1))

structure Ordered (x : Frame) (R K : ℕ) (d : Atlas) : Prop where
  link : Linked x.s x.a R x.N K x.H x.z
  sweep : Sweep x.s x.a #[] R x.N K x.H d.1
  inv : Inverse d.1 d.2

section Syntax
variable {F : Type} [Field F] [DecidableEq F]

theorem checkedCuts : Checked F (fun x => keep x (cuts x)) := by
  have a : Move F (fun z : Source × Tape => (z.1.1,z.1.2.1,z.1.2.2,z.2)) := by certify_cost
  have b : Move F (fun z : Virtual.Params × Array ℕ =>
      ((z.1.1,z.1.2.1,z.1.2.2.1),z.2)) := by certify_cost
  have make : Checked F (fun y : Source => extend y 0 ((0,0) : Token)) :=
    .extend (.pair .index .index) (.lit .index 0) (.lit (.pair .index .index) _)
  exact .pipe make (.output (.input a Virtual.checkedOrder) b)

theorem checkedBuild : Checked F (fun x => keep x (build x)) :=
  checkedStage checkedCuts (checkedRight checkedInverse)

end Syntax

variable {x : Frame} {R K r u v i j e f : ℕ} {d : Atlas}

private theorem addEmpty {P : Array ℕ → Prop} {n m : ℕ}
    (next : Tape → Run (Array ℕ))
    (h : P (next #[]).1 ∧ (next #[]).2 ≤ 82+44*n+311*m) :
    let z := Cost.bind (alloc 0 ((0,0) : Token)) next
    P z.1 ∧ z.2 ≤ 84+44*n+311*m := by
  simp only [Cost.bind,alloc,Array.replicate_zero]
  exact ⟨h.1,by omega⟩

theorem cuts_spec (h : Linked x.s x.a R x.N K x.H x.z) :
    let z := cuts (task x R K)
    Sweep x.s x.a #[] R x.N K x.H z.1 ∧
      z.2 ≤ 84+44*radix R K x.H+311*events x.a #[] := by
  have empty : Sample.Fits R K #[] := by simp [Sample.Fits]
  have run := order_spec h.reg empty
  exact addEmpty (P := Sweep x.s x.a #[] R x.N K x.H)
    (fun q => Virtual.order ((R,K,x.H),x.s,x.a,q)) ⟨⟨h.reg,empty,run.1⟩,run.2⟩

private theorem includeInverse (h : Linked x.s x.a R x.N K x.H x.z) (a : Source → Run (Array ℕ))
    (work : let y := a (task x R K)
      Sweep x.s x.a #[] R x.N K x.H y.1 ∧ y.2 ≤ 84+44*radix R K x.H+311*events x.a #[]) :
    let z := stage a (fun z => inverse z.2) (task x R K)
    Ordered x R K z.1 ∧ z.2 ≤ 700*(R+K+x.H+x.a.size+1) := by
  obtain ⟨s,c⟩ := work
  obtain ⟨b,w⟩ := inverse_spec s.sorted.toPermutation
  simp only [stage,Cost.bind,keep]
  refine ⟨⟨h,s,b⟩,?_⟩
  simp only [radix,events,Array.size_empty] at c w
  omega

theorem build_spec (h : Linked x.s x.a R x.N K x.H x.z) :
    let z := build (task x R K)
    Ordered x R K z.1 ∧ z.2 ≤ 700*(R+K+x.H+x.a.size+1) :=
  includeInverse h cuts (cuts_spec h)

theorem Ordered.size (h : Ordered x R K d) : d.1.size = 2*x.a.size := by
  rw [h.sweep.sorted.size]
  rfl

theorem Ordered.pos (h : Ordered x R K d) (he : e < events x.a #[]) :
    inverseAt d.2 e = position d.1 e :=
  h.inv e (he.trans_eq h.sweep.sorted.size.symm)

theorem Ordered.left (h : Ordered x R K d) (hr : r < R) :
    start d r = position d.1 (enter (r+1)) :=
  h.pos (enter_lt (h.link.reg.root_live hr) _)

theorem Ordered.right (h : Ordered x R K d) (hr : r < R) :
    stop d r = position d.1 (leave (r+1))+1 :=
  congrArg (·+1) (h.pos (leave_lt (h.link.reg.root_live hr) _))

theorem Ordered.range (h : Ordered x R K d) (hr : r < R) :
    start d r < stop d r ∧ stop d r ≤ events x.a #[] := by
  have live := h.link.reg.root_live hr
  rw [h.left hr,h.right hr]
  exact ⟨Nat.lt_succ_of_lt (h.sweep.increasing live),
    h.sweep.sorted.pos_lt (leave_lt live _)⟩

theorem Ordered.disjoint (h : Ordered x R K d) (hr : r < i) (hi : i < R) :
    stop d r ≤ start d i := by
  have less := hr.trans hi
  rw [h.right less,h.left hi]
  apply h.sweep.disjoint (h.link.reg.root_live less) (h.link.reg.root_live hi)
  left
  rw [owner,owner,h.link.reg.root _ less,h.link.reg.root _ hi]
  exact hr

end GMP.Near.Cascade
