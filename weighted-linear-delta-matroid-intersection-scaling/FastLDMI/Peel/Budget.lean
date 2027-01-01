import FastLDMI.Peel.Credit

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

def bill (M β R : ℕ) (s : Fin k → Event V K) (J : Finset (Fin k)) (c : Fin k → ℕ) :=
  4 + 200*M^2*J.card + 24000*β*R*M^2*(2*J.card + R*credit s J + M*(5 * ∑ a ∈ J, c a))

theorem affordable (L : Unroll.Path P U s) (t : Latest J u)
    (j : J.card ≤ M^2) (a : 1 ≤ M) (β R : ℕ) (c : Fin k → ℕ) :
    30 + J.card*57 +
    budget M β R (s u).scope.card (part s J u).card (5 * ∑ a ∈ part s J u, c a) +
      bill M β R s (J \ part s J u) c ≤ bill M β R s J c := by
  have d : part s J u ⊆ J := filter_subset ..
  have y := drop_credit L t
  have p : 1 ≤ (part s J u).card := card_pos.mpr ⟨_,center L t⟩
  have r := card_sdiff_add_card_eq_card d
  have e := sum_sdiff d (f:=c)
  have b : 1 ≤ M^2 := one_le_pow₀ a
  have x : 30 + J.card*57 + (30+17*M^2) + (4+200*M^2*(J \ part s J u).card) ≤
      4+200*M^2*J.card := by
    have q := Nat.mul_le_mul_left (M^2) (drop_card L t)
    linarith only [q,b,j]
  have w : (part s J u).card+1+R*(s u).scope.card + M*(5*∑ a ∈ part s J u,c a) +
      (2*(J \ part s J u).card + R*credit s (J \ part s J u) +
        M*(5*∑ a ∈ J \ part s J u,c a)) ≤
      (2*J.card + R*credit s J + M*(5*∑ a ∈ J,c a)) := by
    linarith only [Nat.mul_le_mul_left R y,p,r,congrArg (M * ·) e]
  have m := Nat.mul_le_mul_left (24000*β*R*M^2) w
  unfold bill Scant.budget toll
  linarith only [x,m]

end
end FastLDMI.Peel
