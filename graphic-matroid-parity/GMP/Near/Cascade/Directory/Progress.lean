import GMP.Near.Cascade.Directory.Visit

/-!
# Postorder invariant and catalog lengths

An unprocessed slot has a zero-length slice. For a processed slot
the length is at most the physical catalog bound times the number
of remaining levels, since each child's list is sampled by halves.
-/

namespace GMP.Near.Cascade.Directory

open GMP.Near.Sample GMP.Near.Virtual GMP.Near.Route GMP.Near.Radix
open GMP.Reduction.ArrayCode

def volume (n : ℕ) (a : Spans) := ∑ r ∈ Finset.range n, (span a r).2

def Complete (z : Context) (K : ℕ) (w : State) (r : ℕ) :=
  Merge.Filled (plan z w.2 r) w.1 (span w.2 r) ∧ (span w.2 r).2 ≤ limit z K r

structure Progress (z : Context) (K i : ℕ) (w : State) : Prop where
  size : w.2.size = z.M
  volume : w.1.size = Directory.volume z.M w.2
  complete : ∀ r, Before z i r → Complete z K w r
  idle : ∀ r, ¬Before z i r → span w.2 r = (0,0)

def start (z : Context) : State := (#[],Array.replicate z.M (0,0))

def Height (z : Context) (K r : ℕ) := (2*K+2)*(z.x.H-z.x.dep (r/160))

variable {z : Context} {R K r s i j : ℕ} {w : State} {d : Bool}

theorem empty_span (r n : ℕ) : span (Array.replicate n (0,0)) r = (0,0) := by
  by_cases h : r < n <;> simp [span,h]

theorem initial (z : Context) (K : ℕ) : Progress z K 0 (start z) := by
  refine ⟨Array.size_replicate,?_,fun _ p => (Nat.not_lt_zero _ p.2).elim,?_⟩
  · simp [volume,start,empty_span]
  exact fun r _ => empty_span r _

theorem Progress.skip (b : Progress z K i w) (a : Ready z R K) (off : enabled z i ≠ true) :
    Progress z K (i+1) w :=
  ⟨b.size,b.volume,fun r before => b.complete r ((a.omit off).mp before),
    fun r idle => b.idle r (mt (a.omit off).mpr idle)⟩

theorem Progress.child (b : Progress z K i w) (a : Ready z R K) (p : At z i r) (d : Bool) :
    let t := span w.2 (Directory.child z r d)
    Merge.In w.1 t ∧ MonotoneKeys (Merge.keysAt w.1 t) t.2 ∧ t.2 ≤ Height z K r := by
  by_cases active : live z (Directory.child z r d)
  · obtain ⟨done,le⟩ := b.complete _ ((p.children a d).mp active)
    have eq : z.x.dep (z.x.down (r/160) d) = z.x.dep (r/160)+1 :=
      (a.neighbor active).1.depth_eq a.first.link
    rw [limit,child_slot,eq,Nat.add_sub_add_right] at le
    exact ⟨done.1,done.sorted,le⟩
  dsimp only
  rw [b.idle _ (mt (p.children a d).mpr active)]
  exact ⟨Nat.zero_le _,fun _ _ _ no => (Nat.not_lt_zero _ no).elim,Nat.zero_le _⟩

theorem Progress.good (b : Progress z K i w) (a : Ready z R K) (p : At z i r) :
    Merge.Good (plan z w.2 r) w.1 := by
  have l := b.child a p false
  have h := b.child a p true
  exact Merge.Good.of_children a.second p.1.bound l.1 h.1 l.2.1 h.2.1

theorem Progress.bound (b : Progress z K i w) (a : Ready z R K) (p : At z i r) :
    Merge.count (plan z w.2 r) ≤ limit z K r := by
  have l := (b.child a p false).2.2
  have m := (b.child a p true).2.2
  have low := a.second.short p.1.bound
  have high := a.tree.height (show Live z.x.a (r/160) from p.1)
  rw [limit,show z.x.H+1-z.x.dep (r/160) = z.x.H-z.x.dep (r/160)+1 by omega,Nat.mul_succ]
  change _ ≤ Height z K r+(2*K+2)
  simp only [Merge.count,Merge.total,Merge.sizes,Directory.plan]
  omega

end GMP.Near.Cascade.Directory
