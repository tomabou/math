import Rank2.Forest.BristlePoll
import Rank2.Meso.Cache

/-! The primary cache contains the raw columns at the pivots and
their current normalization representatives. All index sets here
are fixed by earlier arithmetic comparisons. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Cup
open Code Run Internal Meso.Cache
open scoped Classical

variable {I J L T K : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype T]
    {m n p h : ℕ} [Field K] [DecidableEq K] {A : Wire}
    {Y Z : Memory m p} {f : Y.nodes → Z.nodes} {S : Finset Y.nodes}
    {C D : Mid m K} {b d : Right m K} {R : EntryTable m p K}
    {x : A K} {g : Gauge K} {y : Code A (Forecast.Rows m)}

def cols [DecidableEq J] (e : I → J) : Finset J := Finset.univ.image e

omit [Fintype J] in
theorem size [DecidableEq J] (e : I → J) : (cols e).card ≤ Fintype.card I :=
  Finset.card_image_le.trans (by simp)

omit [Fintype J] in
theorem grows [DecidableEq J] (e : I → J) (q : T → J) :
    (cols (Sum.elim e q) \ cols e).card ≤ Fintype.card T := by
  refine le_trans (Finset.card_le_card ?_) (size q)
  intro i hi
  obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp hi
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp he
  cases k with
  | inl a => exact (hn (Finset.mem_image_of_mem e (Finset.mem_univ _))).elim
  | inr a => exact Finset.mem_image_of_mem q (Finset.mem_univ _)

def main (Y : Memory m p) (e : I → Line m) := needs Y (cols e)

theorem main_size (Y : Memory m p) (e : I → Line m) :
    (main Y e).card ≤ 2*Fintype.card I :=
  (needs_card ..).trans (Nat.mul_le_mul_left _ (size e))

omit [DecidableEq K] in
theorem main_grows (hb : Bond f S C D b d) (hy : Y.Canonical b) (hz : Z.Canonical d)
    (hd : Live Z.forest.active d) (e : I → Line m) (q : T → Line m) :
    (main Z (Sum.elim e q) \ main Y e).card ≤ 2*Fintype.card T + (novel f S).card :=
  (needs_added hb hy hz hd _ _).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (grows e q)) _)

abbrev Pair (n : ℕ) (Y : Memory m p) (e : I → Line m) :=
  Both (Mat (Fin n) ↥(main Y e)) (Mat (Line m) ↥(main Y e))

def pack (Y : Memory m p) (e : I → Line m) (L : Matrix (Fin n) (Line m) K)
    (C : Mid m K) : Pair n Y e K :=
  (L.submatrix id Subtype.val,C.submatrix id Subtype.val)

abbrev Terminal (m : ℕ) (e : I → Fin p) := Mat (Line m) ↥(cols e)

def packRight (e : I → Fin p) (R : EntryTable m p K) : Terminal m e K :=
  R.submatrix id Subtype.val

variable {e : I → Line m} {r : I → Fin p} {M : Matrix J (Line m) K}
    {a : Code A (Mat J ↥(main Y e))} {q : Code A (Terminal m r)}

def lookup (r : I → Fin p) (q : Code A (Terminal m r)) : Bank A (Line m) I :=
  fun i j => Code.get q i ⟨r j,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

theorem reads (ha : Meets (q.run (height g) x) (packRight r R) 0 0)
    (hr : Small g h R) : Delivers g (lookup r q) x (R.submatrix id r) 4 h := by
  intro i j
  exact ⟨(get_meets _ _ ha).weaken le_rfl (Nat.zero_le _),hr _ _⟩

def raw (Y : Memory m p) (e : I → Line m) (a : Code A (Mat J ↥(main Y e))) :
    Bank A J (Line m) :=
  fun i j => if hj : j ∈ main Y e then Code.get a i ⟨j,hj⟩ else .lit false

def projected (Y : Memory m p) (e : I → Line m) (a : Code A (Mat J ↥(main Y e)))
    (y : Code A (Forecast.Rows m)) : Bank A J I :=
  fun i j => Forecast.project Y.cover (raw Y e a) y i (e j)

theorem delivered (ha : Meets (a.run (height g) x) (M.submatrix id Subtype.val) 0 0)
    (hv : Y.forest.Valid C b R) (hm : Small g h M)
    (hy : Cost g y x (PredictionCode.measured Y.cover.parent C b (levels m)) 0 h) :
    Delivers g (projected Y e a y) x ((M*Y.forest.Q C b).submatrix id e) 20 (4*h+7) := by
  intro i j
  have hj : e j ∈ cols e := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  refine Meso.Cache.projected (q := raw Y e a) (M := M) (i := i) (w := 4) hv hy hj ?_
  intro t ht
  change t ∈ main Y e at ht
  rw [raw,dite_eq_left ht]
  exact ⟨(get_meets _ _ ha).weaken le_rfl (Nat.zero_le _),hm _ _⟩

end Rank2.Forest.Cup
