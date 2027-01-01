import FastLDMI.Audit.CellOrigin.Trigger

/-!
# Following the first forced scatter

The square and its first block are identified by the actual results of
labeling, partitioning, and evaluating terms. The right fold performs this
block after the remaining blocks. Its two final writes are given by writes.
-/

open LDMI Matrix
namespace FastLDMI.Audit.CellOrigin
open Arbor Unroll Tier Tier.Install Pulse

noncomputable section
variable {V K A : Type} [DecidableEq V] [Field K] {k m : ℕ}
open Thaw Peel Shear Batched

namespace Trigger

theorem flush_head (T : MM.Seed) (z : ℕ) (i : V) (l : List V)
    (b : List (Term V V K)) (u : List (List (Term V V K))) (A : Matrix V V K) :
    let R := (Pulse.vector (i::l)).val
    let M := (Parcel.kernel T z R R (Pulse.vector b).val).val
    (Thaw.flush T z (i::l) (b::u) A).val =
      (Parcel.scatter R R M (Thaw.flush T z (i::l) u A).val).val := by
  simp only [Thaw.flush,roll,ref_val,Parcel.block,bind_val]

theorem fires {v : Axis V} {r : List (Event V K)} {A : Matrix V V K}
    (h : Active v r A) :
    0 < v.len ∧ ∃ (o : Event V K) (xs : List (Item V K)) (i : V) (l : List V)
      (b : List (Term V V K)) (u : List (List (Term V V K))),
      (Thaw.labels v (rev r []).val).val = tag o :: xs ∧
      let events := (sift (tag o) (tag o :: xs)).val.1
      let d := (dim (tag o).1).val
      let terms := (Thaw.extract v A events).val
      (collect v o.scope).val = i::l ∧ (chunks d terms).val = b::u := by
  obtain ⟨p,o,xs,e,f,g⟩ := h
  obtain ⟨i,l,a⟩ := List.exists_cons_of_ne_nil f
  obtain ⟨b,u,c⟩ := List.exists_cons_of_ne_nil g
  exact ⟨p,o,xs,i,l,b,u,e,a,c⟩

theorem square_front (T : MM.Seed) (v : Axis V) (d : ℕ) (C : Finset V)
    (L : List (Term V V K)) (A : Matrix V V K) {i : V} {l : List V}
    {b : List (Term V V K)} {u : List (List (Term V V K))}
    (a : (collect v C).val = i::l) (c : (chunks d L).val = b::u) :
    let z := (External.sq d).val
    let R := (Pulse.vector (i::l)).val
    let M := (Parcel.kernel T z R R (Pulse.vector b).val).val
    (applySquare T v d C L A).val =
      (Parcel.scatter R R M (Thaw.flush T z (i::l) u A).val).val := by
  rw [applySquare,bind_val,bind_val,bind_val,a,c]
  exact flush_head _ _ _ _ _ _ _

end Trigger

end
end FastLDMI.Audit.CellOrigin
