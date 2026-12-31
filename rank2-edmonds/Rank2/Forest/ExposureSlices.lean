import Rank2.Forest.ExposureExit

/-! One entire univariate polynomial is produced per slice.
Its coefficient-generation cost is a dimension-independent
constant plus the charged extraction of the six-position chart. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose.Device
open Internal Internal.Cut Play
open Pencil Transfer
open scoped Classical

variable {m d k i j n w h c b' U : ℕ} {K : Type} [Field K] [DecidableEq K]
  {a : Left m K} {C R : Mid m K} {b : Right m K} {x y r t : Fin m}
  {g : Gauge K} {z : Fin d → K} {u : Fin m → K} {D : Book m k K}
  {G : Roads m} {S : Schedule m} {σ : Fin 6 → Fin m} {M : Surface m K}

abbrev degree := Axis.degree 6
abbrev Samples := Universe 6
abbrev Coefficients := Point (degree+1)
abbrev Enough (d : ℕ) := degree+1 ≤ d

def front (z : Fin d → K) (hd : Enough d) : Samples → K :=
  z ∘ Fin.castLE hd

omit [Field K] [DecidableEq K] in
theorem front_inj (hz : Function.Injective z) (hd : Enough d) :
    Function.Injective (front z hd) :=
  hz.comp (Fin.castLE_injective hd)

def grid (m k : ℕ) (J : Finset (Fin 6)) (θ : Pattern 6) (hd : Enough d) :
    Code (Desk d m k) (Point 6) :=
  .tab (fun i => if i ∈ J then .atIdx .fst ((θ i).castLE hd) else .lit false)

theorem grid_ok (e : Data g h z u D) (J : Finset (Fin 6)) (θ : Pattern 6) (hd : Enough d) :
    Cost g (grid m k J θ hd) (entry z u D) (mesh J (front z hd) θ) 24 h := by
  have h₀ (i : Fin 6) :
      Cost g (if i ∈ J then .atIdx .fst ((θ i).castLE hd) else .lit false :
        Code (Desk d m k) Scalar) (entry z u D) (mesh J (front z hd) θ i) 2 h := by
    by_cases hi : i ∈ J
    · rw [ite_eq_left hi,mesh,ite_eq_left hi]
      exact e.fst.get _
    rw [ite_eq_right hi,mesh,ite_eq_right hi]
    exact (Cost.lit _ _ false).weaken (by decide) e.positive
  have hh := Cost.table h₀
  rw [Fintype.card_fin] at hh
  exact hh

structure Slice (m : ℕ) where
  sites : Fin 6 → Fin m
  active : Finset (Fin 6)
  pattern : Pattern 6
  coord : Fin 6
  slot : Slot 6

def Slice.atValue (s : Slice m) (M : Surface m K) (z' : Samples → K) (x : K) :=
  let N := window M s.sites
  Slot.test N.lhs N.mid N.rhs (Function.update (mesh s.active z' s.pattern) s.coord x) s.slot

def Slice.produce (s : Slice m) (k : ℕ) (hd : Enough d) : Code (Desk d m k) Coefficients :=
  .seq (.pair (grid m k s.active s.pattern hd) (subF d k s.sites))
    (Axis.coefficients s.coord s.slot)

def Slice.poly (s : Slice m) (M : Surface m K) (z' : Samples → K) : Samples → K :=
  val (Axis.coefficients s.coord s.slot) (mesh s.active z' s.pattern,window M s.sites)

theorem Slice.value (s : Slice m) (M : Surface m K) (z' : Samples → K) (x : K) :
    Fast.value (s.poly M z') x = s.atValue M z' x :=
  Axis.value s.coord s.slot _ _ _

def sliceCap := Finset.univ.sup (fun p : Fin 6 × Slot 6 => cap (Axis.coefficients p.1 p.2))

theorem cap_slice (s : Slice m) :
    cap (Axis.coefficients s.coord s.slot) ≤ sliceCap :=
  Nat.le_of_lt_succ (Axis.below (fun p : Fin 6 × Slot 6 => cap (Axis.coefficients p.1 p.2))
    (s.coord,s.slot))

def sliceW (k : ℕ) := 24+subW k+sliceCap
def sliceH (k h : ℕ) := max (subH k h) (sliceCap*(subH k h+1))

theorem slice_ok (e : Data g h z u D) (s : Slice m) (hd : Enough d) :
    Cost g (s.produce k hd) (entry z u D) (s.poly D.flat (front z hd))
      (sliceW k) (sliceH k h) := by
  have hh := (grid_ok e s.active s.pattern hd).pair (sub_ok e s.sites)
  rw [max_eq_right (show h ≤ subH k h from Book.readH_ge ..)] at hh
  exact (hh.fixed (Axis.coefficients s.coord s.slot)).weaken
    (Nat.add_le_add_left (cap_slice s) _) (max_le_max le_rfl (Nat.mul_le_mul_right _ (cap_slice s)))

end Rank2.Expose.Device

