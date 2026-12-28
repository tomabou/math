import GMP.Near.Geo.Boxes

/-!
# Immutable dyadic blocks of an insertion history

The block (h,j) covers the point numbers from j·2^h up to,
and excluding, (j+1)·2^h. It is built once when its last
member arrives.
-/

namespace GMP.Near.Geo

open GMP.Near.Micro

abbrev Block := ℕ × ℕ

namespace Block

def start (u : Block) := u.2 * 2^u.1
def stop (u : Block) := (u.2+1) * 2^u.1
def length (u : Block) := 2^u.1
def slot (u : Block) (i : ℕ) := start u + i
def member (u : Block) (i : ℕ) := start u ≤ i ∧ i < stop u
def complete (H n : ℕ) (u : Block) := u.1 ≤ H ∧ u.2 < n/2^u.1
def recent (n h : ℕ) : Block := (h,n/2^h-1)
def selected (n h : ℕ) := n/2^h % 2 = 1

variable {u v : Block} {n i j h H : ℕ}

theorem width (u : Block) : stop u = start u + length u := Nat.succ_mul _ _

theorem pos (u : Block) : 0 < length u := two_pos _

theorem complete_iff : complete H n u ↔ u.1 ≤ H ∧ stop u ≤ n := by
  rw [complete,stop,← Nat.le_div_iff_mul_le (two_pos u.1)]
  rfl

theorem covered (a : complete H n u) {i : ℕ} (hi : member u i) : i < n :=
  hi.2.trans_le (complete_iff.mp a).2

theorem slot_mem (hi : i < length u) : member u (slot u i) := by
  rw [member,width,slot]
  omega

theorem index (hi : member u i) : i-start u < length u ∧ slot u (i-start u) = i := by
  rw [member,width] at hi
  unfold slot
  omega

theorem locate : member u i ↔ i/2^u.1 = u.2 := by
  rw [member,start,stop,← Nat.le_div_iff_mul_le (two_pos u.1),
    ← Nat.div_lt_iff_lt_mul (two_pos u.1)]
  omega

theorem separated (h : u.1 = v.1) (a : member u i) (b : member v i) : u = v := by
  have e := locate.mp a
  rw [h,locate.mp b] at e
  exact Prod.ext h e.symm

theorem picked (hh : h ≤ H) (ok : selected n h) : complete H n (recent n h) := by
  unfold selected at ok
  refine ⟨hh,?_⟩
  change n/2^h-1 < n/2^h
  have : 0 < n/2^h := Nat.pos_of_ne_zero (fun eq => by simp [eq] at ok)
  omega

theorem cover (hn : n ≤ 2^H) (hi : i < n) :
    ∃ h ≤ H, selected n h ∧ member (recent n h) i := by
  have bound : n < 2^(H+1) := by rw [pow_succ]; omega
  obtain ⟨j,hj,h⟩ := Split.exists (hi.trans bound) bound hi.ne
  have q := h.order hi
  have a := h.1
  rw [next_high,next_high] at a
  refine ⟨j,Nat.le_of_lt_succ hj,q.2,locate.mpr ?_⟩
  change high i j = high n j-1
  unfold digit at q
  omega

end Block
end GMP.Near.Geo
