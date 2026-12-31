import Rank2.Device.Indices.Base
import Rank2.UniformForest.BenchFace
import Rank2.Forest.RootAddress
import Rank2.Forest.QueueScreen

/-! Changing row types in the augmentation loop. In particular, names
stored across two iterations carry no recursive history of direct sums. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

namespace Rank2.Device.Indices
open Online Online.Address Forest Epoch UniformForest.Interior

variable {m n p : ℕ} {s : Lane m p} {e : Departure s}
  {Y : Memory m p} {A : Type}

theorem roots (i : Y.nodes) :
    (key i).size ≤ m.size ∧
    (@key _ (Space.Renovate.keys Y) i).size ≤ m.size ∧
    (@key _ (QueueOrder.orderKey Y) i).size ≤ 2*m.size+1 := by
  refine ⟨key_size _, @key_size _ (Space.Renovate.keys Y) _, ?_⟩
  have ht := key_size (QueueOrder.ticket Y i)
  refine ht.trans ((product_size _ _).trans ?_)
  change (m+1).size + m.size ≤ _
  have := succ_size m
  omega

/-- The physical addresses supplied by the two current enumerations. -/
theorem resident (v : Resident s) :
    (@span _ v.rows.addr).size ≤ m.size+1 ∧ (@span _ v.cols.addr).size ≤ m.size+1 ∧
    v.rows.numbering.size.size ≤ m.size+1 ∧ v.cols.numbering.size.size ≤ m.size+1 := by
  rw [v.rows.correct,v.cols.correct,OnlineRename.size v.rows,OnlineRename.size v.cols]
  exact ⟨(Nat.size_le_size v.leftSpan).trans (width_size _),
    (Nat.size_le_size v.rightSpan).trans (width_size _),
    (Nat.size_le_size v.first).trans (width_size _),
    (Nat.size_le_size v.second).trans (width_size _)⟩

/-- An exact cardinality reindexing is used on the run branch of
`Link.counter`, after its two cardinality guards succeed. -/
theorem compact (h : Fintype.card s.I ≤ width m) (g : Fintype.card s.J ≤ width m) :
    Dense (Rename.lane s).I ∧ Dense (Rename.lane s).J ∧
    (span (Rename.lane s).I).size ≤ m.size+1 ∧
    (span (Rename.lane s).J).size ≤ m.size+1 :=
  ⟨Dense.fin _,Dense.fin _,(Nat.size_le_size h).trans (width_size _),
    (Nat.size_le_size g).trans (width_size _)⟩

/-- Width of the right-hand index before the final renaming. -/
theorem second (v : Resident s) (j : Design m n p)
    {q t : Thin.Choice (Fin p)} (hi : Function.Injective (Link.finalMap e q t)) :
    (span (Link.First e q)).size ≤ m.size+4 ∧
      (span (Link.Second e q t)).size ≤ m.size+4 := by
  have hh := Fintype.card_le_of_injective _ hi
  simp only [Link.Second,Link.First,Fintype.card_sum,Fintype.card_fin] at hh
  have hp := j.right
  have hv := v.rightSpan
  have h₁ : span (Link.Second e q t) ≤ 5*width m := by
    change span s.J + q.1 + t.1 ≤ _
    omega
  have h₂ : span (Link.First e q) ≤ 5*width m := (Nat.le_add_right _ _).trans h₁
  exact ⟨scaled_size h₂,scaled_size h₁⟩

open Swing

/-- The transient column index and each of its restrictions to a component. -/
theorem stretched (v : Resident s) {l : Thin.Choice (Line m)}
    (hi : Function.Injective (pivot s l)) :
    (span (SpaceIndex s l)).size ≤ m.size+6 ∧
    ∀ B : Support m, (span (Space.Slots B (pivot s l))).size ≤ m.size+6 := by
  have h : span (SpaceIndex s l) ≤ 16*width m := by
    rw [width,Nat.add_comm]
    exact Handover.spanBound v hi
  exact ⟨scaled_size h,fun _ => scaled_size h⟩

/-- The seven input groups of one materialization. Node subtypes retain
the root coordinate of the ambient forest. -/
theorem incoming_span (D : Swing e) :
    span D.Incoming = 2*e.size + 9*m := by
  change 2*e.size+(2*m+(2*m+(2*m+(m+(m+m))))) = _
  omega

theorem incoming (D : Swing e) (j : Design m n p)
    (he : s.delay + e.size ≤ j.block) : (span D.Incoming).size ≤ m.size+5 := by
  have hb : j.block ≤ width m := j.terms.bound
  have h : span D.Incoming ≤ 11*width m := by
    rw [incoming_span]
    unfold width at *
    omega
  exact scaled_size h

/-- Both comparisons against table positions and pivots stay short.
There is no restriction on the number of subsequent persistent writes. -/
theorem incoming_table (D : Swing e) (j : Design m n p)
    (he : s.delay + e.size ≤ j.block) [Listing D.Incoming]
    (f : D.Incoming → Run A) (changes : List (D.Incoming × A)) :
    Fits (changes.foldl (fun t q => (t.put q.1 q.2).val)
      (Listing.collect f).val) (m.size+5) :=
  ((Standard.collect f).bits.mono (incoming D j he)).writes changes


/-- The reindexed array used by `OnlineFeed` has shape `Fin t`. -/
theorem incoming_dense (D : Swing e) (j : Design m n p)
    (he : s.delay + e.size ≤ j.block) {t : ℕ} (ht : t = Fintype.card D.Incoming)
    (u : Ordinal.Names (Fin t)) (f : Fin u.n → Run A) :
    Fits (u.scatter f).val (m.size+5) := by
  have h := ht.le.trans (card_span D.Incoming)
  exact (Standard.scatter _ _).bits.mono
    ((Nat.size_le_size h).trans (incoming D j he))

end Rank2.Device.Indices
