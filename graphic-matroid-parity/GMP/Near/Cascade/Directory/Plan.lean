import GMP.Near.Cascade.Merge.Proof
import GMP.Near.Visit.Host

/-!
# Rooted forest of first-coordinate columns

There are 160 independent columns per retained host. The virtual
child relation preserves the column number. The second-coordinate
owner is the address of the host-column pair.
-/

namespace GMP.Near.Cascade.Directory

open GMP.Near.Sample GMP.Near.Virtual GMP.Near.Route GMP.Near.Radix
open GMP.Reduction.ArrayCode

/-- The two frames refer to the same physical store. Only the second
frame contains the actual store buffers. -/
abbrev Slice := (ℕ × ℕ × ℕ) × Tape × Journal × Tape × Array ℕ
abbrev Context := (Slice × Atlas) × Frame × Atlas
abbrev Spans := Array Merge.Span
abbrev State := Merge.Page × Spans

def Context.x (z : Context) : Frame := (z.1.1.1,z.2.1.2.1,z.1.1.2)
def Context.d (z : Context) := z.1.2
def Context.y (z : Context) := z.2.1
def Context.e (z : Context) := z.2.2
def Context.M (z : Context) := z.x.a.size*160
def Context.L (z : Context) := z.d.1.size*160

def index (u t : ℕ) := u*160+t

def child (z : Context) (r : ℕ) (d : Bool) := index (z.x.down (r/160) d) (r%160)

def live (z : Context) (r : ℕ) := Live z.x.a (r/160)

def time (z : Context) (r : ℕ) := index (position z.d.1 (leave (r/160))) (r%160)

def Before (z : Context) (i r : ℕ) := live z r ∧ time z r < i

def limit (z : Context) (K r : ℕ) := (2*K+2)*(z.x.H+1-z.x.dep (r/160))

def span (a : Spans) (r : ℕ) : Merge.Span := a[r]?.getD (0,0)

def plan (z : Context) (a : Spans) (r : ℕ) : Merge.Source :=
  (z.y,z.e,r,span a (child z r false),span a (child z r true))

structure Ready (z : Context) (R K : ℕ) : Prop where
  tree : Route.Ready z.x R K
  first : Ordered z.x R K z.d
  second : Ordered z.y z.M K z.e

variable {z : Context} {R K r s t u v i j : ℕ} {d f : Bool}

theorem columns (z : Context) : z.M = Visit.listCount z.x := by
  unfold Context.M Visit.listCount
  rw [Nat.mul_assoc]

theorem limit_mod (r : ℕ) : r%160 < 160 := Nat.mod_lt _ (by decide)

theorem index_slot (u : ℕ) (ht : t < 160) : index u t/160 = u :=
  Visit.pair_div u ht

theorem index_role (u : ℕ) (ht : t < 160) : index u t%160 = t :=
  Visit.pair_mod u ht

theorem child_slot (z : Context) (r : ℕ) (d : Bool) :
    child z r d /160 = z.x.down (r/160) d := index_slot _ (limit_mod r)

theorem child_role (z : Context) (r : ℕ) (d : Bool) :
    child z r d %160 = r%160 := index_role _ (limit_mod r)

theorem live.bound (h : live z r) : r < z.M :=
  (Nat.div_lt_iff_lt_mul (by decide : 0 < 160)).mp (Live.bound h)

theorem live.time (h : live z r) (a : Ready z R K) : Directory.time z r < z.L := by
  have lt := a.first.sweep.sorted.pos_lt (leave_lt h #[])
  rw [← a.first.sweep.sorted.size] at lt
  exact Visit.pack_lt lt (limit_mod r)

theorem Before.monotone (h : Before z i r) (le : i ≤ j) : Before z j r :=
  ⟨h.1,h.2.trans_le le⟩

theorem Ready.eq (a : Ready z R K) (p : live z r) (q : live z s)
    (eq : time z r = time z s) : r = s := by
  have key : position z.d.1 (leave (r/160)) = position z.d.1 (leave (s/160)) := by
    unfold time index at eq
    omega
  have slot := a.first.sweep.locate (leave_lt p _) (leave_lt q _) key
  unfold leave at slot
  unfold time index at eq
  omega

theorem Ready.finish (a : Ready z R K) : Before z z.L r ↔ live z r :=
  ⟨And.left,fun p => ⟨p,p.time a⟩⟩

theorem Ready.neighbor (a : Ready z R K) (p : live z (child z r d)) :
    Neighbor z.x.s z.x.a z.x.z (r/160) d (z.x.down (r/160) d) := by
  unfold live at p
  rw [child_slot] at p
  exact (a.tree.tree.get (a.tree.tree.reg.positive p)).mp rfl

theorem Ready.earlier (a : Ready z R K) (p : live z (child z r d)) :
    time z (child z r d) < time z r := by
  have edge := a.neighbor p
  have upper := edge.1.upper a.first.link
  have less := (a.first.sweep.nested upper.1 edge.1.1 upper.2).2
  rw [time,child_slot,child_role,time]
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right less (by decide : 0 < 160)) _

theorem Ready.unique (a : Ready z R K) (p : live z (child z r d))
    (eq : child z r d = child z s f) : r = s ∧ d = f := by
  have first := a.neighbor p
  have second := a.neighbor (show live z (child z s f) from eq ▸ p)
  have role := congrArg (·%160) eq
  have slot := congrArg (·/160) eq
  rw [child_role,child_role] at role
  rw [child_slot,child_slot] at slot
  rw [slot] at first
  have host := first.1.2.2.symm.trans second.1.2.2
  simp only [host] at first
  exact ⟨by omega,first.2.symm.trans second.2⟩

end GMP.Near.Cascade.Directory
