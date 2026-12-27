import AlgorithmCost
import SCInstances
import Mathlib.Order.Interval.Finset.Fin

/-!
# The two deterministic grids

In characteristic zero each grid coordinate is built by summing indicators
of smaller positions. In the extension K(t), the coefficient buffer for
t^i is produced by the program Scalar.certPower in AlgorithmField.
-/

set_option autoImplicit false
noncomputable section
namespace BoundedRank.Algorithm

variable {d n g r c : ℕ} {F : Type} [Field F]

def gridSize (s : Budget d) (n : ℕ) := limit s n 1 + 1

omit [Field F] in
theorem grid_big {s : Budget d} {x : Fin (gridSize s n) → F}
    (inj : Function.Injective x) : limit s n 1 < (WS.grid x).card := by
  rw [WS.grid_card inj]
  exact Nat.lt_succ_self _

theorem poly_gridSize {X : Type} {size N : X → ℕ} (s : Budget d) (hn : PBound size N) :
    PBound size (fun x => gridSize s (N x)) := by
  have dn := hn.mul (.const d)
  have deg := dn.add ((PBound.const (height s 1)).mul (dn.add (.const 1)))
  exact (((WS.pbound_count s hn).mul deg).add deg).add (.const 1)

def powers (K : Type) [Field K] (g : ℕ) (i : Fin g) : Aux K :=
  algebraMap (Polynomial K) (Aux K) (Polynomial.X ^ (i : ℕ))

theorem powers_injective (K : Type) [Field K] (g : ℕ) : Function.Injective (powers K g) := by
  intro i j e
  have eq : (Polynomial.X : Polynomial K)^i.val = Polynomial.X^j.val :=
    IsFractionRing.injective (Polynomial K) (Aux K) e
  exact Fin.ext (by simpa using congrArg Polynomial.natDegree eq)

theorem powers_bound (K : Type) [Field K] (g : ℕ) : VBound g (powers K g) :=
  fun i => (ht_gridPow K i).trans i.isLt.le

def naturals (F : Type) [Field F] (g : ℕ) (i : Fin g) : F := (i.val : F)

theorem naturals_injective [CharZero F] (g : ℕ) : Function.Injective (naturals F g) :=
  fun _ _ e => Fin.ext (Nat.cast_injective (R := F) e)

private theorem partial_count (i : Fin g) :
    (∑ j : Fin g, if j.val < i.val then (1 : F) else 0) = naturals F g i := by
  have eq : Finset.univ.filter (fun j : Fin g => j.val < i.val) = Finset.Iio i := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Iio,Fin.lt_def]
  rw [← Finset.sum_filter,eq,Finset.sum_const,Fin.card_Iio]
  simp [naturals]

variable [Height F]

theorem naturals_bound (F : Type) [Field F] [Height F] (g : ℕ) : VBound g (naturals F g) := by
  have h (i : ℕ) : ht (i : F) ≤ i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ]
      exact (ht_add _ _).trans (by rw [ht_one]; omega)
  exact fun i => (h i).trans i.isLt.le

def gridCost (g : ℕ) := (g+1)*((g+1)*(11+1+0+3)+1+2)

def certNaturals {X : Type} [Carrier F X] {P : X → Prop} (g : ℕ) :
    Cert F P (fun _ => naturals F g) (gridCost g) := by
  let Q (q : X × Fin g) := P q.1
  let t (q : X × Fin g) (j : Fin g) := if j.val < q.2.val then (1 : F) else 0
  let y := Cert.id (F := F) (P := fun v : (X × Fin g) × Fin g => Q v.1)
  let cmp := y.snd.val.lt y.fst.snd.val
  let indicator := (cmp.branch Cert.one Cert.zero).congr (g := fun v => t v.1 v.2)
    (by intro v _; simp [t])
  let entry := Cert.sum (P := Q) (f := t) (s := 0) indicator
    (by intro q _ j; unfold t; split <;> simp)
  let grid := Cert.tab (P := P) (f := fun _ => naturals F g)
    (entry.congr (fun q _ => partial_count q.2))
  exact grid.weaken (by rw [Fintype.card_fin]; exact le_rfl)

theorem poly_gridCost {X : Type} {size G : X → ℕ} (hg : PBound size G) :
    PBound size (fun x => gridCost (G x)) :=
  (hg.add (.const 1)).mul ((((hg.add (.const 1)).mul (.const 15)).add (.const 1)).add (.const 2))

end BoundedRank.Algorithm
