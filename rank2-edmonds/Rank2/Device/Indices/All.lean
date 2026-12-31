import Rank2.Device.Indices.Scans
import Rank2.Complete.Binary

/-! A single polynomial covers the rational precision result, the
header bounds and the address families in Scope. All three concern
the same input dimensions. This is a statement about those families,
not an automatic check of all integer arithmetic in arbitrary closures.
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace Rank2.Device.Indices
open Polynomial UniformResult Precision
variable {n p m c Q L : ℕ} {W : Wire} {a : W ℚ}
    {r : Run (ℕ × Support m)} {P : ℕ[X]}

structure Certificate (n p c Q : ℕ) (a : W ℚ) (r : Run (ℕ × Support m))
    (L b : ℕ) : Prop where
  precision : ∃ t ≤ b, Complete.Lengths (A:=W) n p a r t
  headers : Headers n p m (RightBasis.size n p m) c L
  addresses : ∀ k ≤ m, Scope k c Q b
  labels : ∀ k ≤ m, Sources k (Online.Batch.scale Q k).val b
  subcount : ∀ i ≤ r.work, i.size ≤ b

noncomputable def envelope (c Q : ℕ) (P : ℕ[X]) : ℕ[X] :=
  P + C 8192 * (X + C c.size + C Q.size + C 16)

theorem envelope_eq (c Q L : ℕ) (P : ℕ[X]) :
    (envelope c Q P).eval L = P.eval L + word c Q L := by
  simp only [envelope,eval_add,eval_mul,eval_X,eval_C,word]

theorem certificate (hx : Complete.Lengths (A:=W) n p a r (P.eval L))
    (hd : (2+n+p+m).size ≤ L+3) (c Q : ℕ) :
    Certificate (W:=W) n p c Q a r L ((envelope c Q P).eval L) := by
  rw [envelope_eq]
  refine ⟨⟨_,Nat.le_add_right ..,hx⟩,headers hd (RightBasis.size_le ..) _,?_,?_,?_⟩
  · intro k hk
    exact scope ((Nat.size_le_size (show k ≤ 2+n+p+m by omega)).trans hd)
      (Nat.le_add_left ..)
  · intro k hk
    exact sources (c:=c) (Q:=Q) (L:=L) ((Nat.size_le_size (show k ≤ 2+n+p+m by omega)).trans hd)
      (Nat.le_add_left ..)
  exact fun _ hi => (Nat.size_le_size hi).trans (hx.work.trans (Nat.le_add_right ..))

/-- Apply to the `Complete.Binary` component of `Rank2.compiled`.
The constants are fixed before the input dimensions, and the
factored and dense input formats have their own length functions. -/
theorem binary {f : Resize.Algorithm} (hf : Complete.Binary f) (c Q : ℕ) :
    ∃ R S : ℕ[X], ∀ n p m,
      (∀ x : Data n p m ℚ,
        let L := binaryLength x
        Certificate (W:=Data n p m) n p c Q x (f ℚ bits x) L (R.eval L)) ∧
      (∀ x : Audit.Dense.Buffers n p m ℚ, Audit.Dense.Promise 2 x →
        let L := Audit.Dense.binary x
        Certificate (W:=Audit.Dense.Buffers n p m) n p c Q x (Resize.dense f bits x) L
          (S.eval L)) := by
  obtain ⟨R,S,h⟩ := hf
  refine ⟨envelope c Q R,envelope c Q S,fun n p m => ⟨?_,?_⟩⟩
  · intro x
    exact certificate (W:=Data n p m) ((h n p m).1 x) (dimensions x) c Q
  intro x hx
  exact certificate (W:=Audit.Dense.Buffers n p m) ((h n p m).2 x hx)
    (Audit.Dense.dimension_le x) c Q

end Rank2.Device.Indices
