import FastLDMI.Shear.Sparse

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Shear
open Arbor Polar Unroll Isle Small Shade Veil
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype W] [DecidableEq W]
  {C D J : Finset V} {P Q : Input V K} {i j h : V} {L M N : Matrix V V K}
  {x y : Store V K} {z : Answer V K} {o : Event V K} {r s : List (Event V K)}
  {X Y : Stripe V K} {t n B c k : ℕ} {f : V → K} {φ : Finset V → Bool} 
  {A : Matrix V W K} {E : Matrix W V K} {l : List V} {b : Bool}
open Pulse
variable [DecidableEq K]

theorem sweep (w : Axis W) (g : W → K) (f : V → K) (A : Matrix V W K)
    (d : l.Nodup) (i : V) (k : W) :
    (roll l ref A (hit w g f)).val i k =
      A i k + (if i ∈ l then g k * f i else 0) := by
  induction l with
  | nil => simp [roll]
  | cons j l ih =>
    obtain ⟨n,p⟩ := List.nodup_cons.mp d
    rw [roll]
    simp only [ref_val,hit_val]
    by_cases a : i = j
    · subst i; simp [ih p,n]
    simp [a,ih p]

theorem sparse_time (w : Axis W) (h : V) (f : V → K) (A : Matrix V W K)
    (d : l.Nodup) :
    (sparse w l h f A).time ≤
      7 + 57*l.length + 20*w.len*(Armed.ink l.toFinset f).card := by
  suffices (roll l ref A (hit w (A h) f)).time ≤
      3 + 57*l.length + 20*w.len*(Armed.ink l.toFinset f).card by
    simp only [sparse,bind_time,Pulse.read]
    omega
  induction l with
  | nil => simp [roll,Armed.ink]
  | cons j l ih =>
    obtain ⟨n,p⟩ := List.nodup_cons.mp d
    have b := ih p
    have t := hit_time w (A h) f j (roll l ref A (hit w (A h) f)).val
    rw [roll]
    dsimp only [ref_val,ref_time,List.length_cons]
    have e : j ∉ Armed.ink l.toFinset f := by simp [Armed.ink,n]
    by_cases a : f j = 0
    · have r : Armed.ink (j::l).toFinset f = Armed.ink l.toFinset f := by
        simp [Armed.ink,filter_insert,a]
      rw [r]
      rw [if_neg (not_not.mpr a)] at t
      omega
    have r : Armed.ink (j::l).toFinset f = insert j (Armed.ink l.toFinset f) := by
      simp [Armed.ink,filter_insert,a]
    rw [r,card_insert_of_notMem e,Nat.mul_add (20 * w.len),mul_one]
    rw [if_pos a] at t
    omega

theorem sparse_val (w : Axis W) (h : V) (f : V → K) (A : Matrix V W K)
    (d : l.Nodup) (g : ∀ j, j ∉ l → f j = 0) :
    (sparse w l h f A).valᵀ = Aᵀ * add h f := by
  ext i j
  rw [Matrix.transpose_apply,right]
  change (roll l ref A (hit w (A h) f)).val j i = _
  rw [sweep _ _ _ _ d]
  by_cases a : j ∈ l
  · rw [if_pos a];rfl
  simp [a,g _ a]


end
end FastLDMI.Shear
