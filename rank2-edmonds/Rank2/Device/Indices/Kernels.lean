import Rank2.Device.Indices.Matrix
import Rank2.Device.Indices.Elimination
import Rank2.OnlineMatrix.Online

/-! Index bounds attached to the actual rectangular kernels, all
dimensions allowed. Source dictionaries are not assumed canonical.
The output dictionaries and all vector accesses are checked here.
For the incoming keys of a lookup, use a bound on its source.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace Rank2.Device.Indices
open Online Online.Address
variable {I J T K : Type} [Field K] [DecidableEq K]
    [Address I] [Address J] [Address T] [Listing I] [Listing J] [Listing T]
    [Fintype I] [Fintype J] [Fintype T] (C : UniformMM.Config) (n : ℕ)

theorem mul (f : K → ℕ) (x : Storage (MM.Args I J T) K) :
    let i := (Ordinal.Names.index I).val
    let j := (Ordinal.Names.index J).val
    let k := (Ordinal.Names.index T).val
    let v := Ordinal.onMul C n f x
    let p := (C.build n i.n j.n k.n).tape
    let a := (Ordinal.pack i k x.1).val
    let b := (Ordinal.pack k j x.2).val
    MatrixFits v.val (span I).size (span J).size ∧
      (Array.reach p).size ≤ max (span I).size (max (span J).size
        (max (span T).size v.work.size)) ∧ Array.produced f p (a,b) = 0 := by
  intro i j k v p a b
  have h := Array.product C n f a b
  have hu : (C.run n f a b).work ≤ v.work :=
    (Nat.le_add_left ..).trans (Nat.le_add_right ..)
  refine ⟨unpack_matrix i j _,(Nat.size_le_size h.access).trans ?_,
    Nat.eq_zero_of_le_zero h.peak⟩
  have ha := (ordinals i).1
  have hb := (ordinals j).1
  have hc := (ordinals k).1
  have ht := Nat.size_le_size hu
  rw [Nat.size_le]
  exact max_lt (Nat.size_le.mp (ha.trans (le_max_left ..)))
    (max_lt (Nat.size_le.mp (hb.trans ((le_max_left ..).trans (le_max_right ..))))
      (max_lt (Nat.size_le.mp (hc.trans ((le_max_left ..).trans
        ((le_max_right ..).trans (le_max_right ..))))) (Nat.size_le.mp
          (ht.trans ((le_max_right ..).trans
            ((le_max_right ..).trans (le_max_right ..)))))))

theorem gauss (f : K → ℕ) (x : Storage (Mat I J) K) :
    let i := (Ordinal.Names.index I).val
    let j := (Ordinal.Names.index J).val
    let v := Ordinal.onGauss C n f x
    let p := (UniformElim.build C n i.n j.n).tape
    let a := (Ordinal.pack i j x).val
    MatrixFits v.val.2 (span J).size (span I).size ∧
      (Array.reach p).size ≤ max (span I).size (max (span J).size v.work.size) ∧
      Array.produced f p a ≤ 2*n.size+1 ∧ v.val.1.size ≤ 2*n.size+1 := by
  intro i j v p a
  have h := Array.eliminate C n f a
  have hu : (UniformElim.run C n f a).work ≤ v.work :=
    (Nat.le_add_left ..).trans (Nat.le_add_right ..)
  refine ⟨unpack_matrix j i _,(Nat.size_le_size h.access).trans ?_,h.peak,h.out.1⟩
  have ha := (ordinals i).1
  have hb := (ordinals j).1
  have ht := Nat.size_le_size hu
  rw [Nat.size_le]
  exact max_lt (Nat.size_le.mp (ha.trans (le_max_left ..)))
    (max_lt (Nat.size_le.mp (hb.trans ((le_max_left ..).trans (le_max_right ..))))
      (Nat.size_le.mp (ht.trans ((le_max_right ..).trans (le_max_right ..)))))

end Rank2.Device.Indices
