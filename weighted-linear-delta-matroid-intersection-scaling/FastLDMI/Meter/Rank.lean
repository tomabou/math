import FastLDMI.Meter.Unit

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Meter
open Arbor Polar Motion Isle Stability
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}

variable {k n : ℕ} {r s : ℤ}

def width (C : Finset V) (x : Store V K) (i : V) (r : ℤ) :=
  (C.filter fun j => r ≤ joint x i j).card

def rank (C : Finset V) (x : Store V K) (i : V) (k : ℕ) : ℤ :=
  (Nat.findGreatest (fun t => t = 0 ∨ k ≤ width C x i t) (x.heightAt i) : ℤ)

theorem rank_nonneg (C : Finset V) (x : Store V K) (i : V) (k : ℕ) :
    0 ≤ rank C x i k := Int.ofNat_nonneg _

theorem rank_cap (C : Finset V) (x : Store V K) (i : V) (k : ℕ) :
    rank C x i k ≤ joint x i i := by
  rw [height,rank,Int.ofNat_le]
  exact Nat.findGreatest_le _

theorem rank_spec (a : 0 < rank C x i k) :
    k ≤ width C x i (rank C x i k) := by
  have y := Nat.findGreatest_spec (P:=fun t => t = 0 ∨ k ≤ width C x i t)
    (Nat.zero_le (x.heightAt i)) (.inl rfl)
  rcases y with y|y
  · rw [rank,y] at a; contradiction
  exact y

theorem rank_at (a : 0 < k) (b : 0 < r) (c : k ≤ width C x i r) :
    r ≤ rank C x i k := by
  have h := card_pos.mp (a.trans_le c)
  obtain ⟨j,g⟩ := h
  have d := (mem_filter.mp g).2.trans (highest x i j)
  rw [height] at d
  have y := Nat.le_findGreatest (P:=fun t => t = 0 ∨ k ≤ width C x i t)
    (show r.toNat ≤ x.heightAt i by omega) (.inr (by rw [Int.toNat_of_nonneg b.le]; exact c))
  unfold rank
  omega

theorem rank_mono (a : 0 < k) (b : 0 ≤ u) {D : Finset V}
    (w : ∀ t, u < t → width D y i t ≤ width C x i (t-u)) :
    rank D y i k ≤ rank C x i k + u := by
  by_cases g : u < rank D y i k
  · exact sub_le_iff_le_add.mp (rank_at a (sub_pos.mpr g)
      ((rank_spec (b.trans_lt g)).trans (w _ g)))
  have := rank_nonneg C x i k; omega

theorem rank_shift (a : 0 < k) (b : 0 ≤ u) (z : Shift C x y u) (v : i ∈ C) :
    rank C y i k ≤ rank C x i k + u := by
  refine rank_mono a b fun t _ => card_le_card ?_
  intro j g
  obtain ⟨w,p⟩ := mem_filter.mp g
  exact mem_filter.mpr ⟨w,sub_le_iff_le_add.mpr (p.trans (z i v j w))⟩

def size (C : Finset V) (x : Store V K) (i : V) :=
  (C.filter fun j => x.m i = x.m j).card

theorem rank_zero (b : size C x i < k) : rank C x i k = 0 := by
  by_contra q
  have g := (rank_nonneg C x i k).lt_of_ne (Ne.symm q)
  apply (not_le.mpr b) ((rank_spec g).trans _)
  apply card_le_card
  intro j e
  obtain ⟨r,s⟩ := mem_filter.mp e
  refine mem_filter.mpr ⟨r,?_⟩
  by_contra u
  rw [joint,if_neg u] at s
  omega


end
end FastLDMI.Meter
