import NR53.Drive

/-! The horizon, remaining branch lengths, and contact slack constraints
are read by one pass over N(m+2) scalar positions. -/
set_option autoImplicit false
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs
variable {F U H : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} {E : R.Resolution}
  {x : Data F} {a : Desk F} {s : State F H (Fin n)} {i j : Fin n}
variable {y : Drive F} {z : MapData F} {g : Guide E}

def due (y : Drive F) (z : MapData F) (i : ℕ) : ℕ :=
  if wideAt z i then y.2.2.1 else
  if rateAt z i = -1 then y.2.2.2 i else y.2.2.1

def edgeLimit (y : Drive F) (z : MapData F) (i j : ℕ) : ℕ :=
  if markAt z i = markAt z j then y.2.2.1 else
  if bend y.1.1 z i j = 0 then y.2.2.1 else
  allowedFor y.2.2.1 (y.1.2 i + y.1.2 j) (rateAt z i + rateAt z j)

def baseLimit (y : Drive F) (z : MapData F) (i : ℕ) : ℕ :=
  if raySource y.1.1 z i = 0 then y.2.2.1 else
  allowedFor y.2.2.1 (y.2.1 + y.1.2 i) (-1 + rateAt z i)

def stride (y : Drive F) := y.1.1.1.2 + 2
def atLimit (y : Drive F) (z : MapData F) (i j : ℕ) : ℕ :=
  if j < y.1.1.1.2 then edgeLimit y z i j else
  if j = y.1.1.1.2 then baseLimit y z i else due y z i

def ticks (y : Drive F) (z : MapData F) :=
  leastTime y.2.2.1 (y.1.1.1.1 * stride y) (fun k => atLimit y z (k / stride y) (k % stride y))

def travel (y : Drive F) := (rootMap y,ticks y (rootMap y))

theorem flat_forall {b m : ℕ} {f : ℕ → ℕ → Prop} (e : 0 < m) :
    (∀ k < b*m, f (k/m) (k%m)) ↔ ∀ i < b, ∀ j < m, f i j := by
  constructor
  · intro h i a j v
    have t : j+m*i < b*m := calc
      _ < m+m*i := by omega
      _ = (i+1)*m := by ring
      _ ≤ b*m := Nat.mul_le_mul_right m a
    have w := h _ t
    rwa [Nat.add_mul_div_left _ _ e,Nat.div_eq_of_lt v,zero_add,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt v] at w
  · intro h k v
    exact h _ ((Nat.div_lt_iff_lt_mul e).mpr v) _ (Nat.mod_lt _ e)

theorem ticks_iff (y : Drive F) (z : MapData F) (t : ℕ) :
    t ≤ ticks y z ↔ t ≤ y.2.2.1 ∧ ∀ i < y.1.1.1.1,
      t ≤ due y z i ∧ t ≤ baseLimit y z i ∧
      ∀ j < y.1.1.1.2, t ≤ edgeLimit y z i j := by
  rw [ticks,least_iff,flat_forall (f := fun i j => t ≤ atLimit y z i j)
    (show 0 < stride y by unfold stride; omega)]
  refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun _ => ?_
  unfold stride atLimit
  constructor
  · intro h
    refine ⟨?_,?_,fun j m => by simpa [m] using h j (by omega)⟩
    · simpa using h (y.1.1.1.2+1) (by omega)
    · simpa using h y.1.1.1.2 (by omega)
  · rintro ⟨d,b,w⟩ j _
    split
    next a => exact w j a
    · split <;> assumption

end NR53.Front
