import Rank2.Device.Indices.Schedule
import Rank2.OnlineMatrix.Pack
import Rank2.UniformElim.Tower

/-! Key and dimension bounds on entry to, within and on return from the
online rectangular linear algebra kernels. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace Rank2.Device.Indices
open Online Online.Address UniformMM
variable {I J A K : Type}

/-- The outer and inner tables use different ordinals. They do not
multiply the widths of each other's addresses. -/
def MatrixFits (x : Store I (Store J A)) (b c : ℕ) :=
  Fits x b ∧ ∀ i, Fits (x.read i).val c

theorem MatrixFits.mono {x : Store I (Store J A)} {b c u v : ℕ}
    (h : MatrixFits x b c) (hb : b ≤ u) (hc : c ≤ v) : MatrixFits x u v :=
  ⟨h.1.mono hb,fun i => (h.2 i).mono hc⟩

theorem MatrixFits.put {x : Store I (Store J A)} {b c : ℕ}
    (h : MatrixFits x b c) (i : I) (j : J) (a : A) :
    MatrixFits (x.put i (((x.read i).val.put j a).val)).val b c := by
  classical
  refine ⟨h.1.write _ _,fun t => ?_⟩
  rw [Store.read_put]
  split
  · exact (h.2 i).write _ _
  · exact h.2 t

section
variable [Address I] [Address J]

theorem collect_matrix [Listing I] [Listing J] (f : I → J → Run K) :
    MatrixFits (Listing.collect fun i => Listing.collect (f i)).val
      (span I).size (span J).size := by
  refine ⟨(Standard.collect _).bits,fun i => ?_⟩
  rw [Listing.read]
  exact (Standard.collect _).bits

theorem unpack_matrix (u : Ordinal.Names I) (v : Ordinal.Names J)
    (a : Array2 K u.n v.n) :
    MatrixFits (Ordinal.unpack u v a).val (span I).size (span J).size := by
  unfold Ordinal.unpack
  refine ⟨(Standard.scatter _ _).bits,fun i => ?_⟩
  rw [u.scatter_inv]
  exact (Standard.scatter _ _).bits

theorem ordinals [Fintype I] (u : Ordinal.Names I) :
    u.n.size ≤ (span I).size ∧
    ∀ i : Fin u.n, i.val.size ≤ (span I).size ∧
      (@key _ u.keys i).size ≤ (span I).size := by
  have h := u.count.le.trans (card_span I)
  exact ⟨Nat.size_le_size h,fun i =>
    ⟨Nat.size_le_size (i.isLt.le.trans h),key_size (u.atPos i)⟩⟩

theorem number [Fintype I] [Numbered I] (x : Option I) :
    (Numbered.serial x).size ≤ (span I).size :=
  Nat.size_le_size ((Numbered.serial_bound _).trans (card_span _))

end

variable {n i j k r t d : ℕ}

theorem pack_steps (x : Fin i) (y : Fin n) (u : ℕ) (hu : u ≤ x.val) :
    (UniformMM.copies n y.val u).val.size ≤ i.size+n.size := by
  have ht : (UniformMM.copies n y.val u).val ≤ (pack x y).val.val := by
    change (UniformMM.copies n y.val u).val ≤ (UniformMM.copies n y.val x.val).val
    rw [copies_val,copies_val]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hu) _
  exact (Nat.size_le_size (ht.trans (pack x y).val.isLt.le)).trans (mul_size _ _)

theorem unpack_steps (u : Fin (i*n)) :
    u.val.size ≤ i.size+n.size ∧
    (u.val-n).size ≤ i.size+n.size ∧
    (unpack n i u).val.1.val.size ≤ i.size ∧
    (unpack n i u).val.2.val.size ≤ n.size := by
  have h := (Nat.size_le_size u.isLt.le).trans (mul_size _ _)
  exact ⟨h,(Nat.size_le_size (Nat.sub_le _ _)).trans h,
    Nat.size_le_size (unpack n i u).val.1.isLt.le,
    Nat.size_le_size (unpack n i u).val.2.isLt.le⟩

theorem recursive_dims (T : Rules i j k r) (hd : 2 ≤ d)
    (ht : t ≤ (clock d n).val) :
    let e := tower T t
    e.h.size ≤ n.size*i.size+1 ∧
    e.w.size ≤ n.size*j.size+1 ∧
    e.q.size ≤ n.size*k.size+1 := by
  obtain ⟨a,b,c⟩ := dims T t
  dsimp only
  rw [a,b,c]
  exact ⟨tensor hd ht _,tensor hd ht _,tensor hd ht _⟩

theorem dyadic (C : Config) (ht : t ≤ (clock 2 n).val) :
    (UniformElim.tower C t).side.size ≤ n.size+1 := by
  rw [UniformElim.dyadic_size,Nat.size_pow]
  exact Nat.add_le_add_right (ht.trans (clock_bound (by decide) _)) _

end Rank2.Device.Indices
