import GMP.Queries.Anchor.Node

/-!
# Opening and its entire future scan reserve

The child is a prefix pool during this operation. At the end it
contains exactly the records of the final marked occurrences.
-/

namespace GMP.Queries.Anchor

open GMP.Cost GMP.Structures.Mutations Keys.Index Net
open Keys (Bit)
open Ordered (Table alphabet)

abbrev Local (a d : ℕ) (A : Type) := Node a d A (Pool.Data (Item A))

variable {A Y : Type} {a d n b u l j p : ℕ} {E : Bridge.Config} {t : Test a d A Y}
  {g : Guide A d} {z : A} {q : Table} {s : Local a d A} {v : Entries A d}
  {x : Multiset (Entry A d)} {rate : ℕ → ℕ}

def Idle (E : Bridge.Config) (t : Test a d A Y) (s : Local a d A) :=
  Bridge.Empty E a t s.2

structure Admission (E : Bridge.Config) (g : Guide A d) (q : Table)
    (x : Multiset (Entry A d)) : Prop where
  good : Permitted E g.C g.L g.H g.K q x
  allow : g.permits x
  past : ∀ c i, g.cuts c i → low g.L c+i ∈ alphabet q

def wake (z : A) (a d : ℕ) (t : Test a d A Y) (s : Start A d × Local a d A) :
    Run (Local a d A) :=
  let v := frame (launch z a d t) (s.1.2.1,s.1,s.2.2)
  (((v.1.1,v.1.2.1),v.1.2.2),v.2)

theorem wake_checked (sc : Scalar Bit A) (w : Works (viewTest t) rate) (z : A) :
    Checked Bit (wake z a d t) := by certify_cost [launch_checked sc w z]

def wakePrice (a d h r j p : ℕ) := openingPrice a d h r+2^(d+1)*(j*2*p)

theorem Idle.wake (h : Idle E t s) (w : Works (viewTest t) rate) (pos : 0 < E.F)
    (ad : Admission E g q x) (eq : rows z d v n = x)
    (bounds : Bounded g.fuel g.C g.H l j) (cost : b ≤ l*p) (u : ℕ) :
    let y := Anchor.wake z a d t (((n,E.h),g.scale,q,v),s)
    ∃ k, Active E t g b u (free (Pool.Valid (E.capacity a))) y.1 (x.map strip) k ∧
      y.2+k ≤ (n+1)*wakePrice a d E.h (rate E.h) j p := by
  obtain ⟨old,⟨f,m,act⟩,time⟩ := ad.good.launch eq w pos h u
  have scan := m.listed.charge bounds cost
  rw [show x.card = n by rw [← eq]; exact Structures.Generation.collect_size _ _ _] at scan
  refine ⟨_,⟨rfl,f,x,_,0,m,ad.allow,le_rfl,?_,act,rfl⟩,?_⟩
  · intro c i hi
    left
    simp only [Anchor.wake,frame,Guide.scale,old]
    exact ad.past c i hi
  · simp only [Anchor.wake,frame,Guide.scale,Nat.zero_add]
    rw [wakePrice,Nat.mul_add]
    exact Nat.add_le_add time (scan.trans (Nat.mul_le_mul_right _ n.le_succ))

end GMP.Queries.Anchor
