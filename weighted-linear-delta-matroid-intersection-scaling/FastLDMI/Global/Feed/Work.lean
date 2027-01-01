import FastLDMI.Global.Feed.Transfer

/-! # Superadditive adaptive work and balanced recursion -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Feed
open Delivery Pulse
noncomputable section

variable {V W K α σ : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype W] [DecidableEq W] [DecidableEq K]
    {Y : Finset V} {i : V} {j : W} {v : Axis V}
    {T : MM.Seed} {β γ M R m n a d e L δ : ℕ}
    {s t : Stage V K} {l r z : Pack V K} {H : List Tag} {S : Finset ℕ}
variable {u w : Packet α V K} {p q b : Stream α V K}
    {f : Emitter α V K σ} {x y : σ} {D E : List (V → K)}
variable (cfg : Config T K v (Redo.slots 1) M 1 β γ R S) (menu : Menu S H)
    (ok : Suitable M R γ S l) (domain : Confined l Y)
    (bound : Y.card ≤ a) (limit : mass l ≤ a)

def work (S : Finset ℕ) (M a : ℕ) (p : Stream α V K) (l : Pack V K) :=
  load S M a l + M^2*size p

def quota (β γ R e : ℕ) :=
  1000 + 20*tax β γ R*(e+1)

def budget (β γ R : ℕ) (S : Finset ℕ) (M a d e : ℕ) (p : Stream α V K) (l : Pack V K) :=
  quota β γ R e * ((d+1)*work S M a p l)

structure Weight (M n i e u b : ℕ) : Prop where
  high : n ≤ M^2
  pos : 1 ≤ b
  base : M^2 ≤ b
  width : i ≤ b
  scale : M^2*e ≤ b
  count : e ≤ b
  block : u ≤ b

theorem weight {z₀ : Pack V K} (h : 0 < M) (s : Y.card ≤ M^2) (z : 0 < l.length)
    (r₀ : r.length = p.length) (g : z₀.length = q.length)
    (eq : l = r++z₀) :
    Weight M Y.card (p++q).length (size q) (load S M a r)
      (work S M a (p++q) l) := by
  subst l
  have t := merged S M a r z₀
  have j := base_load z S M a
  have v := one_load h z S a
  have w := (mass_len (r++z₀)).trans (low_load h S a _)
  have x : size q ≤ M^2*size q := Nat.le_mul_of_pos_left _ (by positivity)
  simp only [work,size_add,List.length_append,r₀,g,mul_add] at w ⊢
  constructor <;> omega

theorem sub (S : Finset ℕ) (M a : ℕ) (p q : Stream α V K) (l r : Pack V K) :
    work S M a p l + work S M a (forward l q) r ≤ work S M a (p++q) (l++r) := by
  simp only [work,forward_size,size_add,mul_add]
  have := merged S M a l r
  omega

theorem recursive (β γ R : ℕ) (S : Finset ℕ) (M a d e : ℕ)
    (p q : Stream α V K) (l r : Pack V K) :
    budget β γ R S M a d e p l + budget β γ R S M a d e (forward l q) r +
      quota β γ R e * work S M a (p++q) (l++r) ≤
    budget β γ R S M a (d+1) e (p++q) (l++r) := by
  unfold budget
  rw [← mul_add,← mul_add,← mul_add,add_mul (d+1),one_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (sub S M a p q l r)) _)

end
end FastLDMI.Global.Feed
