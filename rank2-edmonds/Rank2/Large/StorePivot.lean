import Rank2.Large.Order
import Rank2.Large.Match
import Rank2.Large.Explore
import Rank2.Large.Append

/-! Every stored pivot factor is computed from true coordinates. Bound
these semantically by inversion of a sub-basis of the original input
augmented by standard units. Thus no height recurrence across pivots is
needed. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Paint
open Matrix Run Code Cache

variable {I E K : Type} [Field K] [DecidableEq I] [Fintype I] [Online.Address I] [Fintype E] [Online.Address E]
  {n b a s N c t H : ℕ} {g : Gauge K} {A : Matrix I E K}
  {T : Cache.Data (Slot n I) E K s} {o : Owner n I E}
  {X : Matrix (Slot n I) E K}

def baseH (N a : ℕ) := multH N (invH N (a+2)) a
def storeH (N a : ℕ) := 2 * baseH N a + 7

omit [Online.Address I] [Online.Address E] in
theorem Coordinates.small (hx : Coordinates A o X) (ha : Small g a A)
    (hi : Fintype.card I ≤ N) (he : Fintype.card E ≤ N) :
    Small g (baseH N a) X := by
  rintro ⟨k,i⟩ x
  have hb : Small g (a+2) (basis A o k) := by
    intro u j
    simp only [basis,Matrix.of_apply,Matrix.one_apply]
    cases o (k,j) with
    | none =>
      simp only
      split
      · exact (height_one g).trans (by omega)
      · exact (height_zero g).trans (by omega)
    | some y => exact (ha u y).trans (by omega)
  have hu := (isUnit_iff_isUnit_det _).mp (hx.unit k)
  have hv := (hb.inverse hi (isUnit_iff_ne_zero.mp hu)).mul ha hi hi he
  rw [← hx.table] at hv
  exact hv i x

omit [Fintype I] [Fintype E] [Online.Address I] in
theorem delta_height (g : Gauge K) (j k : Slot n I) :
    height g (if k = j then 1 else 0) ≤ 2 := by
  split
  · exact height_one _
  · exact height_zero _

theorem height_div {x y : K} {d : ℕ} (hx : height g x ≤ a) (hy : height g y ≤ d) :
    height g (x/y) ≤ a+d+2 := by
  obtain ⟨_,h₁⟩ := Fits.of_height hx
  obtain ⟨_,h₂⟩ := Fits.of_height hy
  obtain ⟨_,hu⟩ := h₁.div h₂
  exact hu.height_le

omit [Fintype I] [Fintype E] [Online.Address E] [Online.Address I] in
theorem column_height (hx : Small g (baseH N a) X)
    (j : Slot n I) (x : E) (k : Slot n I) : height g (column X j x k) ≤ storeH N a := by
  unfold column
  split
  · exact (height_div (height_sub (delta_height g j k) (hx k x)) (hx j x)).trans
      (by unfold storeH; omega)
  · exact (height_zero g).trans (by unfold storeH; omega)

variable [DecidableEq K]

abbrev Book (n : ℕ) (I E : Type) (s : ℕ) := Tape (Slot n I) E s

def delta (s : ℕ) (j k : Slot n I) : Code (Book n I E s) Scalar :=
  Flow.unitEntry k j

def factor (s : ℕ) (j : Slot n I) (x : E) (k : Slot n I) :
    Code (Book n I E s) Scalar :=
  .cond (Flow.matchKey k.1 j.1)
    (.divide (.sub (delta s j k) (entry s k x)) (entry s j x)) (.lit false)

def factors (s : ℕ) (j : Slot n I) (x : E) : Code (Book n I E s)
    (Both (Table (Slot n I) Scalar) (Table E Scalar)) :=
  .pair (.tab (factor s j x)) (.tab (entry s j))

def turnCost (s N : ℕ) := N * (3*readCost s + 25) + 10
def turnH (N H b : ℕ) := readH N b + flushH N H b + b + 4

omit [Fintype E] [Online.Address E] [Fintype I] in
theorem delta_meets (g : Gauge K) (u : Book n I E s K) (j k : Slot n I) :
    Meets ((delta s j k).run (height g) u) (if k = j then 1 else 0) 9 2 :=
  Flow.unitEntry_ok g u k j

omit [Online.Address E] in
theorem factor_meets (ht : T.Good g (storeH N a) c) (hx : Small g (baseH N a) T.total)
    (hj : Fintype.card (Slot n I) ≤ N) (he : Fintype.card E ≤ N) (hs : s ≤ N)
    (j : Slot n I) (x : E) (k : Slot n I) :
    Meets ((factor s j x k).run (height g) T.tape) (column T.total j x k)
      (2*readCost s+21) (turnH N H (storeH N a)) := by
  unfold factor column
  have hm := Flow.matchKey_ok (W := Book n I E s) k.1 j.1 (height g) T.tape
  by_cases h : k.1 = j.1
  · rw [ite_eq_left h]
    have hq := entry_meets ht hj he hs k x
    have hr := entry_meets ht hj he hs j x
    have ha := Code.op_meets .sub (delta_meets g T.tape j k) hq
      (H := turnH N H (storeH N a))
      (by unfold turnH; omega) (by unfold turnH; omega)
      ((height_sub (delta_height g j k) (hx k x)).trans (by unfold turnH storeH; omega))
    have hb : Arith.div.eval ((if k = j then 1 else 0)-T.total k x) (T.total j x) =
        ((if k = j then 1 else 0)-T.total k x)/T.total j x := by
      by_cases hz : T.total j x = 0 <;> simp [Arith.eval,hz]
    rw [← hb]
    refine (Code.cond_meets (p := .divide (.sub (delta s j k) (entry s k x)) (entry s j x))
      (q := .lit false) (hm.yes h)
      (Code.op_meets .div ha hr le_rfl (by unfold turnH; omega) ?_)).weaken ?_ (by omega)
    · change height g (Arith.div.eval ((if k = j then 1 else 0)-T.total k x) (T.total j x)) ≤ _
      rw [hb]
      exact (height_div (height_sub (delta_height g j k) (hx k x)) (hx j x)).trans
        (by unfold turnH storeH; omega)
    · simp only [Arith.cost]; omega
  · rw [ite_eq_right h]
    have hz : Meets ((Code.lit false : Code (Book n I E s) _).run (height g) T.tape)
        0 1 2 := ⟨rfl,le_rfl,height_zero g⟩
    exact (Code.cond_meets (p := .divide (.sub (delta s j k) (entry s k x)) (entry s j x))
      (q := .lit false) (hm.no h) hz).weaken (by omega) (by unfold turnH; omega)

omit [Online.Address E] in
theorem factors_meets (ht : T.Good g (storeH N a) c) (hx : Small g (baseH N a) T.total)
    (hj : Fintype.card (Slot n I) ≤ N) (he : Fintype.card E ≤ N) (hs : s ≤ N)
    (j : Slot n I) (x : E) :
    Meets ((factors s j x).run (height g) T.tape) (column T.total j x,T.total.row j)
      (N*(3*readCost s+25)) (turnH N H (storeH N a)) := by
  refine (pair_meets (Code.tab_meets (factor_meets (H := H) ht hx hj he hs j x))
    (Code.tab_meets (entry_meets ht hj he hs j))).weaken ?_ ?_
  · calc
      _ ≤ N * (2*readCost s+21+2) + N * (readCost s+2) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hj) (Nat.mul_le_mul_right _ he)
      _ = _ := by ring
  · unfold turnH; omega

end Rank2.Large.Paint
