import GMP.Near.Tiny.Pack

/-!
# Initial state of one small list

Each registration starts with its own local color. After the last
physical registration the implicit digits of the word are all zero.
-/

namespace GMP.Near.Tiny

open GMP.Near.Micro GMP.Cost GMP.Queries.Digit GMP.Near.Fixed

abbrev Seed := (Shape × Short.Library) × ℕ

def width (z : Seed) := Short.extent z.1.2 z.2 * 5

def initialDigit (L : Short.Library) (u i : ℕ) :=
  if i%5 = 4 then i/5+1 else Short.rankAt L u (i/5) (i%5)

def seedDigit (z : Seed) := initialDigit z.1.2 z.2

def initial (z : Seed) :=
  Micro.encode (radix z.1.1) (seedDigit z) (width z)

def digitFormula :
    Formula Bit (fun z : Seed × ℕ => seedDigit z.1 z.2) := by fixed_formula

def initialScan : Scan width initial := by
  unfold initial
  exact Scan.word (X := Seed) (p := fun z => radix z.1.1) (v := seedDigit) (n := width)
    (by fixed_formula) (by fixed_formula) digitFormula

structure Positions (d : Shape) (L : Short.Library) (u s : ℕ) : Prop where
  width : s < rows d
  high : ∀ j < d.1, Short.extent L u ≤ j → color d s j = 0
  rank : ∀ j < Short.extent L u, ∀ t < 4, component d s j t = Short.rankAt L u j t

structure Initial (d : Shape) (L : Short.Library) (u s : ℕ) : Prop where
  pos : Positions d L u s
  distinct : ∀ j < Short.extent L u, color d s j = j+1

variable {d : Shape} {L : Short.Library} {u : ℕ} {y : Bins.Feed} {z : Bins.Depot}

theorem initialDigit_lt (h : Short.Charted y z L d.1) (hu : u < Bins.owners (Bins.file z))
    (i) (hi : i < Short.extent L u*5) : initialDigit L u i < radix d := by
  have le := h.bound hu
  unfold initialDigit radix
  split
  · omega
  next neq =>
    have ht : i%5 < 4 := by omega
    have lt := (h.place hu (by omega : i/5 < Short.extent L u) ht).1
    omega

theorem initial_spec (h : Short.Charted y z L d.1) (hu : u < Bins.owners (Bins.file z)) :
    Initial d L u (initial ((d,L),u)) := by
  have fit := initialDigit_lt h hu
  have lt : initial ((d,L),u) < radix d^(Short.extent L u*5) := encode_lt (pos _) fit
  have le := h.bound hu
  refine ⟨⟨lt.trans_le (Nat.pow_le_pow_right (pos _) (by omega)),?_,?_⟩,?_⟩
  · intro j _ hj
    have low := lt.trans_le (Nat.pow_le_pow_right (pos d) (show Short.extent L u*5 ≤ j*5+4 by omega))
    rw [color,component,field,Nat.div_eq_of_lt low,Nat.zero_mod]
  · intro j hj t ht
    simp only [component,initial,width,seedDigit]
    rw [field_encode (pos _) fit (by omega)]
    simp only [initialDigit,show (j*5+t)%5 = t by omega,show t ≠ 4 by omega,ite_false,
      show (j*5+t)/5 = j by omega]
  intro j hj
  simp only [color,component,initial,width,seedDigit]
  rw [field_encode (pos _) fit (by omega)]
  simp only [initialDigit,show (j*5+4)%5 = 4 by omega,ite_true,
    show (j*5+4)/5 = j by omega]

end GMP.Near.Tiny
