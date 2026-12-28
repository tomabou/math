import GMP.Time.Search.Reservations
import Mathlib.Data.Nat.Find

/-!
# Issuing mutual reservations only once

Checkpoint times are the times at which new reservations are requested.
A batch of immediate unions can be performed between two checkpoints.
The log attaches the future release cell to a reservation only for
analysis. Issuance itself tests eligibility, the two minima and whether
this pair has been issued before.
-/

namespace GMP.Search.LocalGraph

open Finset

variable {T : MergeTree} (G : LocalGraph T)

def Bounded : Prop := ∀ ⦃x y⦄, G.edge x y → x < T.count ∧ y < T.count

structure Mutual (t x y : ℕ) : Prop where
  eligible : G.Eligible t x y
  high : ∀ b, G.Eligible t x b → G.lowKey y ≤ G.lowKey b
  low : ∀ a, G.Eligible t a y → G.highKey x ≤ G.highKey a

variable (check : ℕ → Prop)

/-- This predicate uses only the present and the preceding checkpoints. -/
def New (t x y : ℕ) : Prop :=
  check t ∧ G.Mutual t x y ∧ ∀ u < t, check u → ¬G.Mutual u x y

/-- An analysis set containing every possible issued record in the
finite prefix. -/
private def allTickets (T : MergeTree) (n : ℕ) : Finset Reservation :=
  ((range T.count ×ˢ range T.count) ×ˢ (range (n+1) ×ˢ T.cells 0)).image
    (fun z => ⟨z.1.1,z.1.2,z.2.1,z.2.2⟩)

/-- Decorate the online first-issue events with the cell of the future
join. The size proof allows arbitrary future joins after the prefix. -/
noncomputable def log (n : ℕ) : Finset Reservation := by
  classical
  exact (allTickets T n).filter (fun e =>
    e.release.Cross e.x e.y ∧ G.New check e.issued e.x e.y)

variable {G check} {e f : Reservation} {n t x y : ℕ}

theorem mem_log :
    e ∈ G.log check n ↔ e.issued ≤ n ∧ G.New check e.issued e.x e.y ∧
      e.release ∈ T.cells 0 ∧ e.release.Cross e.x e.y := by
  classical
  rw [log,mem_filter,allTickets,mem_image]
  constructor
  · rintro ⟨⟨⟨⟨a,b⟩,i,c⟩,h,rfl⟩,hc,hn⟩
    simp only [mem_product,mem_range] at h
    exact ⟨Nat.le_of_lt_succ h.2.1,hn,h.2.2,hc⟩
  · rintro ⟨le,hn,hm,hc⟩
    have b := MergeTree.bounds G.valid hm
    have size : e.x < T.count ∧ e.y < T.count := by
      have x := hc.1.2
      have y := hc.2.1.2
      omega
    refine ⟨⟨((e.x,e.y),e.issued,e.release),?_,rfl⟩,hc,hn⟩
    simp only [mem_product,mem_range]
    exact ⟨size,Nat.lt_succ_of_le le,hm⟩

theorem log_ledger (G : LocalGraph T) (check : ℕ → Prop) (n : ℕ) :
    G.Ledger (G.log check n) := by
  constructor
  · intro e he
    obtain ⟨_,⟨_,m,_⟩,hm,hc⟩ := mem_log.mp he
    exact ⟨hm,hc,m.eligible,m.high,m.low⟩
  · rintro ⟨x,y,t,u⟩ ⟨a,b,s,v⟩ he hf (hx : x = a) (hy : y = b)
    subst a b
    obtain ⟨_,⟨ct,mt,pt⟩,hu,cu⟩ := mem_log.mp he
    obtain ⟨_,⟨cs,ms,ps⟩,hv,cv⟩ := mem_log.mp hf
    have ht : t = s := le_antisymm (le_of_not_gt (fun h => pt s h cs ms))
      (le_of_not_gt (fun h => ps t h ct mt))
    have eq : u = v := MergeTree.cross_unique G.valid hu hv cu cv
    rw [ht,eq]

theorem log_bound (G : LocalGraph T) (check : ℕ → Prop) (n : ℕ) :
    (G.log check n).card ≤ 3 * (T.count * (Nat.log 2 T.count + 1)) :=
  (G.log_ledger check n).reservation_bound

theorem New.exists (ct : check t) (m : G.Mutual t x y) :
    ∃ i ≤ t, G.New check i x y := by
  classical
  have h : ∃ i, check i ∧ G.Mutual i x y := ⟨t,ct,m⟩
  obtain ⟨ci,mi⟩ := Nat.find_spec h
  exact ⟨Nat.find h,Nat.find_min' h ⟨ct,m⟩,ci,mi,
    fun u lt cu mu => Nat.find_min h lt ⟨cu,mu⟩⟩

/-- At a checkpoint every mutual edge has a reservation, possibly
issued earlier. -/
theorem Mutual.reserved (m : G.Mutual t x y) (size : G.Bounded)
    (ct : check t) (le : t ≤ n) :
    ∃ e ∈ G.log check n, e.x = x ∧ e.y = y ∧ e.issued ≤ t := by
  obtain ⟨i,hi,new⟩ := New.exists ct m
  obtain ⟨hx,hy⟩ := size m.eligible.1
  have ne : x ≠ y := fun eq => m.eligible.2.2.2 (.inl eq)
  obtain ⟨u,hu,hc⟩ := MergeTree.cross_exists (T := T) (a := 0) (x := x) (y := y)
    (by omega) (by omega) ne
  exact ⟨⟨x,y,i,u⟩,mem_log.mpr ⟨hi.trans le,new,hu,hc⟩,rfl,rfl,hi⟩

end GMP.Search.LocalGraph
