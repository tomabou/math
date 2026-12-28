import GMP.Queries.Channels.Answer
import GMP.Time.Lookup

/-!
# Scalar channels for a color exclusion

Each color bit is indexed twice. The first copy stores physical
coordinates and the second stores static step identifiers. In
both families a member is registered only for the value of its
own bit. The same exclusion can be applied in either family.
-/

namespace GMP.Queries.Classes

open GMP.Cost
open Keys (Bit)
open Keys.Index (Row Legal addr_limit addr_unique)

abbrev Ban := Bool × ℕ

def allowed (z : Ban) (c : ℕ) := z.1 = false ∨ c ≠ z.2

def offset (c i : ℕ) := i*2 + Chunk.bit c (i/2)
def number (b k c i : ℕ) := k*(2*b)+offset c i
def accepts (z : Ban) (j : ℕ) := z.1 = false ∨ j%2 ≠ Chunk.bit z.2 (j/2/2)

variable {k r b c i j : ℕ} {z : Ban}

theorem bit_lt (c i : ℕ) : Chunk.bit c i < 2 := by unfold Chunk.bit; omega

theorem offset_lt (c : ℕ) (h : i < b) : offset c i < 2*b := by
  rw [Nat.mul_comm]
  exact (addr_limit (bit_lt c (i/2)) i).trans_le (Nat.mul_le_mul_right _ h)

theorem number_lt (h : k < r) (c : ℕ) (e : i < b) : number b k c i < r*(2*b) :=
  (addr_limit (offset_lt c e) k).trans_le (Nat.mul_le_mul_right _ h)

theorem accepts_offset :
    accepts z (offset c i) ↔ z.1 = false ∨ Chunk.bit c (i/2) ≠ Chunk.bit z.2 (i/2) := by
  rw [accepts,offset,Keys.Index.addr_read (bit_lt c (i/2)),Nat.add_comm,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (bit_lt c (i/2))]

theorem accepts_sound (h : accepts z (offset c i)) : allowed z c := by
  apply (accepts_offset.mp h).imp_right
  exact fun ne e => ne (by rw [e])

def family (j : ℕ) : Bool := decide (j/2%2 = 1)

def gate {R : Type} (a : Bool) (j : ℕ) (f : R → Bit) (r : R) :=
  if family j = a then f r else 0

theorem lane (a : Bool) {w : ℕ} (hw : w < b/2)
    (ok : z.1 = false ∨ Chunk.bit c w ≠ Chunk.bit z.2 w) :
    ∃ i < b, accepts z (offset c i) ∧ family (offset c i) = a := by
  let i := 2*w+a.toNat
  have h : a.toNat ≤ 1 := by cases a <;> decide
  have val : i/2 = w := by unfold i; omega
  refine ⟨i,by unfold i; omega,?_,?_⟩
  · rwa [accepts_offset,val]
  · rw [family,offset,Keys.Index.addr_read (bit_lt _ _),show i = 2*w+a.toNat from rfl,Nat.add_comm (2*w),
      Nat.add_mul_mod_self_left]
    cases a <;> rfl

theorem accepts_some (a : Bool) (pos : 0 < b/2) (small : c < 2^(b/2)) (ban : z.2 < 2^(b/2))
    (e : allowed z c) : ∃ i < b, accepts z (offset c i) ∧ family (offset c i) = a := by
  rcases e with all|ne
  · exact lane a pos (.inl all)
  rcases lt_or_gt_of_ne ne with lt|gt
  · obtain ⟨i,h,u,v,_⟩ := (Keys.largest small ban).mp lt
    exact lane a h (.inr (by unfold Chunk.bit; omega))
  · obtain ⟨i,h,u,v,_⟩ := (Keys.largest ban small).mp gt
    exact lane a h (.inr (by unfold Chunk.bit; omega))

def digit (x : ℕ × ℕ) : Run ℕ :=
  Cost.bind (Cost.div x.2 2) fun i =>
  Cost.bind (Chunk.scale i) fun m =>
  Cost.bind (Cost.div x.1 m.2) fun y =>
  Cost.mod y 2

theorem digit_checked : Checked Bit digit := by
  certify_cost [Chunk.scale_checked (F := Bit)]

theorem digit_eq (c i : ℕ) : digit (c,i) = (Chunk.bit c (i/2),7+4*(i/2)) := by
  simp only [digit,Chunk.scale_eq,Cost.bind,Cost.div,Cost.mod,Chunk.bit,Prod.mk.injEq]
  exact ⟨True.intro,by omega⟩

end GMP.Queries.Classes
