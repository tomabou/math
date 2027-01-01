import FastLDMI.Peel.Chunk

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Peel
open Arbor Polar Unroll Shear Pulse Parcel Spool
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] {C U D : Finset V} {i j : V} {A : Matrix V W K}
  {a n d k t z m h l β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {P : Input V K} {s : Fin k → Event V K} {o : Event V K} 
  {r : List (Event V K)} {q q' : V → ℤ} {f g : ℤ → ℕ} {x y : ℤ}
  {M R p : ℕ} {Z : List (Move V K)} {b : Bool} {u : Fin k} {L : Unroll.Path P U s}
open Ridge Crossing Scant
variable {J : Finset (Fin k)} {c : Fin k → ℕ}
variable {H B G : Finset (Fin k)} {α γ ρ : Fin k}

def column (s : Fin k → Event V K) (J : Finset (Fin k)) (i : V) :=
  J.sup fun a => if i ∈ (s a).scope then (s a).scope.card.log2 + 1 else 0

def credit (s : Fin k → Event V K) (J : Finset (Fin k)) :=
  ∑ i, column s J i

theorem log_mono (d : n ≤ m) : n.log2 ≤ m.log2 := by
  rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
  exact Nat.log_mono_right d

theorem log_half (d : 2*n ≤ m) (y : 0 < n) : n.log2 + 1 ≤ m.log2 := by
  rw [Nat.log2_def m,if_pos (by omega)]
  exact Nat.add_le_add_right (log_mono (by omega)) _

theorem total_credit (s : Fin k → Event V K) (J : Finset (Fin k)) (v : Axis V) :
    credit s J ≤ v.len * (v.len.log2 + 1) := by
  rw [v.length_eq]
  have e (i : V) : column s J i ≤ (Fintype.card V).log2+1 := by
    refine Finset.sup_le_iff.mpr fun a _ => ?_
    split
    · exact Nat.add_le_add_right (log_mono (card_le_univ _)) _
    omega
  simpa [credit] using sum_le_sum (s:=univ) fun i _ => e i

theorem chop (L : Unroll.Path P U s) (t : Latest J u) (i : V) :
    column s (J \ part s J u) i + (if i ∈ (s u).scope then 1 else 0) ≤ column s J i := by
  by_cases e : i ∈ (s u).scope
  · have v : (s u).scope.card.log2 + 1 ≤ column s J i := by
      unfold column
      exact (if_pos e).symm.le.trans (le_sup (f:=fun a =>
        if i ∈ (s a).scope then (s a).scope.card.log2+1 else 0) t.1)
    rw [if_pos e]
    refine le_trans (Nat.add_le_add_right ?_ _) v
    refine Finset.sup_le_iff.mpr fun a q => ?_
    split
    next y => exact log_half (below L t q y e) (scope_nonempty L _)
    exact Nat.zero_le _
  rw [if_neg e,add_zero]
  exact sup_mono (sdiff_subset)

theorem drop_credit (L : Unroll.Path P U s) (t : Latest J u) :
    credit s (J \ part s J u) + (s u).scope.card ≤ credit s J := by
  have h := sum_le_sum (s:=univ) fun i _ => chop L t i
  rw [sum_add_distrib,← sum_filter] at h
  simpa [credit] using h

theorem drop_card (L : Unroll.Path P U s) (t : Latest J u) :
    (J \ part s J u).card < J.card := by
  have h := card_sdiff_add_card_eq_card (filter_subset (fun a => big (s u) (s a)) J)
  have e := card_pos.mpr (show (part s J u).Nonempty from ⟨_,center L t⟩)
  unfold part at *
  omega

end
end FastLDMI.Peel
