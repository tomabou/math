import FastLDMI.Peel.Phase
import FastLDMI.Peel.Filter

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
variable [DecidableEq K]

def applyTo (T : MM.Seed) (v : Axis V) (w : Axis W) (M n : ℕ) (b : Bool)
    (D : Finset V) (l h : ℕ) (r : List (Event V K)) (A : Matrix V W K) := do
  let t ← ref v.len
  let y ← rev r []
  let z ← index v D l h y
  sweep T v w M n b t z A

theorem apply_ok (F : Setup T K v w M β R) (L : Unroll.Path P U s)
    (e : Bounded s (R*M)) (sh : Short s) (g : Width s D c) (j : k ≤ v.len)
    (l h : ℕ) (b : Bool) (A : Matrix V W K) :
    (applyTo T v w M (M^2) b D l h (List.ofFn s) A).Ensures
      (fun B => Bᵀ = Aᵀ * transport b (omitFlag D l h) (List.ofFn s))
      (12 + 10*k + k*(52+44*v.len) + bill M β R s (active s D l h) c) := by
  have r : (active s D l h).card ≤ v.len := (card_le_univ _).trans ((Fintype.card_fin k).le.trans j)
  have i := sweep_paid F L (convex_active s D l h) e sh g
    (fun _ y => (mem_filter.mp y).2.1) (r.trans F.base) b r A
  rw [active_action] at i
  have u : (index v D l h (List.ofFn s).reverse).val = items s (active s D l h) := by
    rw [index_val,items,active_val]
  have p := index_le v D l h (List.ofFn s).reverse
  rw [List.length_reverse,List.length_ofFn] at p
  have t := rev_time (List.ofFn s) []
  rw [List.length_ofFn] at t
  have y := rev_val (List.ofFn s) []
  rw [List.append_nil] at y
  unfold applyTo
  refine Ensures.mono (Pulse.local_read (Pulse.fixed y t.le (Pulse.fixed u p i))) ?_
  omega

def limit (M β R p : ℕ) := 150000*β*R^3*M^2*(M^2+M*p)

theorem upper (F : Setup T K v w M β R) (j : k ≤ v.len) (d : ∑ a, c a ≤ p)
    (s : Fin k → Event V K) (J : Finset (Fin k)) :
    12 + 10*k + k*(52+44*v.len) + bill M β R s J c ≤ limit M β R p := by
  have t := j.trans F.base
  have e : J.card ≤ M^2 := (card_le_univ J).trans ((Fintype.card_fin k).le.trans t)
  have y := (sum_le_univ_sum_of_nonneg (s:=J) (f:=c) (fun _ => Nat.zero_le _)).trans d
  have z : credit s J ≤ M^2*R := (total_credit s J v).trans (Nat.mul_le_mul F.base F.bits)
  have x := F.scale
  have a := F.side
  have b : 1 ≤ R^2 := one_le_pow₀ (by omega)
  have i : 2*J.card + R*credit s J + M*(5*∑ a ∈ J,c a) ≤ 5*R^2*(M^2+M*p) := by
    linarith only [Nat.mul_le_mul_left R z,Nat.mul_le_mul_left M y,e,
      Nat.mul_le_mul_right (M^2) b,Nat.mul_le_mul_right (M*p) b,Nat.zero_le (M^2)]
  have h := Nat.mul_le_mul_left (24000*β*R*M^2) i
  have u : 1 ≤ M^2 := one_le_pow₀ a
  have r : M^2*M^2 ≤ β*R^3*M^2*(M^2+M*p) := by
    apply Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (Nat.mul_pos F.fuel.pos (pow_pos (by omega) _)))
    omega
  have o := Nat.mul_le_mul t F.base
  have f := Nat.mul_le_mul_left (M^2) u
  have g := Nat.mul_le_mul_left (M^2) e
  unfold bill limit
  linarith only [h,r,o,f,g,t,u]

end
end FastLDMI.Peel
