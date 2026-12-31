import Rank2.Forest.TurnMatrix

/-! Direct access to both factors of the complementary-table change.
The left factor uses one subtraction for its negative entries. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Space.Turn
open Matrix Code Run Frame.Padding
open scoped Classical

variable {I J T K : Type} [Field K] [DecidableEq K]
    (a : Turn I J T) {A : Wire} {g : Gauge K} {x : A K} {h : ℕ}
    {Y : Matrix I J K} {Z : Matrix (I ⊕ T) J K}
    {y : Bank A I J} {z : Bank A (I ⊕ T) J}

def off {H : Type} (b : J → Bool) (y : Bank A H J) : Bank A H J :=
  fun i j => if b j then .lit false else y i j

theorem off_ok {H : Type} {Y : Matrix H J K} {y : Bank A H J}
    (hy : Delivers g y x Y 4 h) (hh : 2 ≤ h) (b : J → Bool) :
    Delivers g (off b y) x (cut b Y) 4 h := by
  intro i j
  rw [off,cut_apply]
  split
  · exact (Gives.zero g x).weaken (by decide) hh
  · exact hy i j

def oldData (y : Bank A I J) : Bank A a.Past J := fun i j => off a.old y i.val j

theorem old_data (hy : Delivers g y x Y 4 h) (hh : 2 ≤ h) :
    Delivers g (a.oldData y) x (a.prior Y) 4 h :=
  (off_ok hy hh _).rows Subtype.val id

variable [DecidableEq I] [DecidableEq J] [DecidableEq T]

def rightData (z : Bank A (I ⊕ T) J) : Bank A a.Steps J
  | .inl d, j => .lit (decide (d.val = j))
  | .inr (.inl t),j => off a.now z (Sum.inr t) j
  | .inr (.inr d),j => off a.now z d.val.val j

theorem right_data (hz : Delivers g z x Z 4 h) (hh : 2 ≤ h) :
    Delivers g (a.rightData z) x (a.rows Z) 4 h := by
  rintro (d|t|d) j
  · change Gives g (.lit (decide (d.val = j))) x (if d.val = j then 1 else 0) 4 h
    by_cases he : d.val = j
    · simp only [he,decide_true,↓reduceIte]
      exact (Gives.one g x).weaken (by decide) hh
    · simp only [he,decide_false,↓reduceIte]
      exact (Gives.zero g x).weaken (by decide) hh
  · exact off_ok hz hh _ (.inr t) j
  · exact off_ok hz hh _ d.val.val j

def leftData (y : Bank A I J) : Bank A a.Next a.Steps :=
  fun i k => match k with
  | .inl d => .sub (.lit false) (arrange a.exchange (a.oldData y) i d.val)
  | .inr (.inl t) =>
    .sub (.lit false) (arrange a.exchange (fun u v => y u.val (a.q v)) i t)
  | .inr (.inr d) => .lit (decide (i = d.val))

theorem left_data (hy : Delivers g y x Y 4 h) (hh : 2 ≤ h) :
    Delivers g (a.leftData y) x (a.left Y) 6 (h+5) := by
  have hn {p : Code A Scalar} {v : K} (hp : Gives g p x v 4 h) :
      Gives g (.sub (.lit false) p) x (-v) 6 (h+5) := by
    have he := (Gives.zero g x).sub hp
    rw [zero_sub] at he
    exact he.weaken le_rfl (by omega)
  rintro i (d|t|d)
  · exact hn (arranged a.exchange (a.old_data hy hh) hh i d.val)
  · exact hn (arranged a.exchange (hy.rows Subtype.val a.q) hh i t)
  · change Gives g (.lit (decide (i = d.val))) x (if i = d.val then 1 else 0) 6 (h+5)
    by_cases he : i = d.val
    · simp only [he,decide_true,↓reduceIte]
      exact (Gives.one g x).weaken (by decide) (by omega)
    · simp only [he,decide_false,↓reduceIte]
      exact (Gives.zero g x).weaken (by decide) (by omega)

end Rank2.Forest.Space.Turn
