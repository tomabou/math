import GMP.Queries.Anchor.Records
import GMP.Queries.Ordered.Inspect

/-!
# Refining the quantiles with thresholds already seen

For the upper part of the T schedule the template uses the
original tour. At an opening, old thresholds are known and
sorted. Add the number of preceding thresholds within the channel
to the monotone quantile number. The size of the range is the SUM
of the two bounds. For a new tour use an empty history.
-/

namespace GMP.Queries.Anchor

open Ordered (Valid Table bits alphabet value rank name total)
open Keys.Index (addr_limit)

abbrev Scale := ℕ × ℕ × ℕ
abbrev Directory := Table × Table

def radix (H K : ℕ) := 2*H+K
def low (L c : ℕ) := c*L
def high (L c : ℕ) := (c+1)*L

def previous (t : Table) (a x : ℕ) := rank t (x+1) - rank t a

def digit (p : Directory) (L H c x : ℕ) :=
  let a := low L c
  let b := high L c
  name p.1 a b H (a+x) + previous p.2 a (a+x)

structure History (t : Table) (L C K : ℕ) : Prop where
  valid : Valid t
  limited : ∀ c < C, total t (low L c) (high L c) ≤ K

variable {A : Type} {d C c H K L M x y a b q : ℕ}
  {p : Directory} {v : Multiset (Entry A d)}
  {t : Table}

theorem ceiling {c : ℕ} (h : x < L) : low L c + x < high L c :=
  addr_limit h c

theorem History.count (s : History t L C K) (hc : c < C) (hx : x < L) :
    previous t (low L c) (low L c+x) ≤ K := by
  exact (Nat.sub_le_sub_right (s.valid.mono (show low L c+x+1 ≤ high L c from ceiling hx)) _).trans
    (s.limited _ hc)

theorem previous_mono (v : Valid t) (a : ℕ) : Monotone (previous t a) :=
  fun _ _ l => Nat.sub_le_sub_right (v.mono (Nat.add_le_add_right l 1)) (rank t a)

theorem agrees (f : Valid p.1) (s : Valid p.2)
    (eq : digit p L H c x = digit p L H c y) :
    name p.1 (low L c) (high L c) H (low L c+x) =
      name p.1 (low L c) (high L c) H (low L c+y) ∧
    rank p.2 (low L c+x+1) = rank p.2 (low L c+y+1) := by
  unfold digit previous at eq
  dsimp only at eq
  have l := s.mono (show low L c ≤ low L c+x+1 by omega)
  have r := s.mono (show low L c ≤ low L c+y+1 by omega)
  rcases le_total (low L c+x) (low L c+y) with h|h
  · have i := f.name_mono (low L c) (high L c) H h
    have j := s.mono (Nat.add_le_add_right h 1)
    omega
  · have i := f.name_mono (low L c) (high L c) H h
    have j := s.mono (Nat.add_le_add_right h 1)
    omega

theorem digit_mono (f : Valid p.1) (s : Valid p.2) (L H c : ℕ) :
    Monotone (digit p L H c) := by
  intro x y le
  exact Nat.add_le_add (f.name_mono _ _ _ (Nat.add_le_add_left le _))
    (previous_mono s _ (Nat.add_le_add_left le _))

theorem old_cut (f : Valid p.1) (s : Valid p.2) (present : low L c+q ∈ alphabet p.2)
    (eq : digit p L H c x = digit p L H c y) :
    x < q ↔ y < q := by
  obtain ⟨i,hi,e⟩ := Ordered.mem_alphabet.mp present
  have m := (agrees f s eq).2
  have a := s.lt (q := low L c+x+1) hi
  have b := s.lt (q := low L c+y+1) hi
  omega

theorem Listed.digit_lt (l : Listed p.1 v L)
    (s : History p.2 L C K) (pos : 0 < H) (ok : Bounds M C L v)
    {r : Entry A d} (hr : r ∈ v) (m : x ∈ tokens (d+1) r.2.2) :
    digit p L H r.2.1.1 x < radix H K := by
  obtain ⟨i,hi,k⟩ := l.covers r hr x m
  obtain ⟨hc,h⟩ := ok.2 _ hr
  have hx := h _ m
  have eq : value p.1 i = low L r.2.1.1+x := congrArg Prod.fst k
  have sm := l.valid.named pos hi (show low L r.2.1.1 ≤ value p.1 i by rw [eq]; omega)
    (show value p.1 i < high L r.2.1.1 by rw [eq]; exact ceiling hx)
  rw [eq] at sm
  exact Nat.add_lt_add_of_lt_of_le sm (s.count hc hx)

end GMP.Queries.Anchor
