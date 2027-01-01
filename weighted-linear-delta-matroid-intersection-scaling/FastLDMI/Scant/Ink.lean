import FastLDMI.Ridge.Main

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Scant
open Arbor Polar Unroll Shear Pulse Parcel Spool
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] {C U D : Finset V} {i j : V} {A : Matrix V W K}
  {a n d k t z m h l β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {P : Input V K} {s : Fin k → Event V K} {o : Event V K} 
  {r : List (Event V K)} {q q' : V → ℤ} {f g : ℤ → ℕ} {x y : ℤ}
  {M R p : ℕ} {Z : List (Move V K)} {b : Bool} {u : Fin k} {L : Unroll.Path P U s}
open Ridge Crossing
variable {J : Finset (Fin k)} {c : Fin k → ℕ}
variable [DecidableEq K]

def count (o : Event V K) := (Armed.ink o.scope o.row).card
def mass (r : List (Event V K)) := (r.map count).sum

def space (C : Finset V) (q : V → ℤ) (f : ℤ → ℕ) :=
  ∑ i ∈ C, f (q i)

theorem inc {z₀ : ℤ} (y : Leg C q o x z₀) :
    count o ≤ 1 + space C q (Parcel.bill x z₀) := by
  have e : Armed.ink o.scope o.row ⊆
      insert o.hub (C.filter fun i => x ≤ q i ∧ q i ≤ z₀) := by
    intro j p
    obtain ⟨a,b⟩ := mem_filter.mp p
    by_cases h : j = o.hub
    · exact mem_insert.mpr (Or.inl h)
    exact mem_insert.mpr (.inr (mem_filter.mpr ⟨y.legal.scope a,y.bounds j h b⟩))
  unfold count space Parcel.bill
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact (card_le_card e).trans ((card_insert_le ..).trans (le_of_eq (add_comm ..)))

theorem spent (d : ∀ i, f i ≤ p) :
    space C (dropHub o q) f ≤ p + space C q f := by
  have x (j : V) : f (dropHub o q j) ≤ (if j = o.hub then p else 0) + f (q j) := by
    by_cases t : j = o.hub
    · rw [if_pos t]; exact (d _).trans (Nat.le_add_right ..)
    simp [dropHub,t]
  unfold space
  apply (sum_le_sum (s:=C) (fun i _ => x i)).trans
  rw [sum_add_distrib,sum_ite_eq']
  split <;> omega

theorem total (e : Stack C r q f) (d : ∀ i, f i ≤ p) :
    mass r ≤ r.length*(1+p) + space C q f := by
  induction e with
  | nil => simp [mass]
  | @cons r q o x y f l _ ih =>
    have d₀ (i : ℤ) : f i ≤ p := (Nat.le_add_left ..).trans (d i)
    change count o + mass r ≤ _
    have s : space C q (fun j => Parcel.bill x y j + f j) =
        space C q (Parcel.bill x y) + space C q f := sum_add_distrib
    rw [s,List.length_cons,Nat.succ_mul]
    have u := spent (C:=C) (o:=o) (q:=q) d₀
    have v := ih d₀
    have w := inc l
    omega

theorem mass_bound (e : Stack C r q f) (d : ∀ i, f i ≤ p) :
    mass r ≤ r.length*(1+p) + C.card*p := by
  apply (total e d).trans
  apply Nat.add_le_add_left
  simpa using (sum_le_sum (s:=C) (fun i _ => d (q i)))

end
end FastLDMI.Scant
