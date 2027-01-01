import FastLDMI.Platter.Search

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Platter
open Global Global.Finder Polar Bundle Arms Arbor Scaling Small Pulse Redo
noncomputable section
set_option synthInstance.maxSize 1800
variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] {F : Chart T I K} {X : Store (Axes T I) K}
    {L A : Square T I K} {x : Bed (Axes T I) K} {H D : Finset (Axes T I)}
    {Y Y₀ : Badge.Info (Axes T I) K} {z : Axes T I → Spoke.Cell (Axes T I) K}
    {N M R γ b c t n f g w a₀ m : ℕ} {ε C : ℝ}
    {d : Plan ε (Axes T I) K} {q : Cap} {h : Compressed.Catalog}
    {s : Surface (plant F) All x L}
    {tt : Axis T} {ii : Axis I} {ll : Axis (Axes T I)}

def pad (u : Bool) (N : ℕ) := if u then 4 else 4*(4*N)^5

theorem pad_ge (u : Bool) (s : 0 < N) : 4 ≤ pad u N := by
  unfold pad
  split
  · exact le_rfl
  exact Nat.le_mul_of_pos_right _ (by positivity)

theorem pad_pow (b : g ≤ 4*N) : g^40 ≤ (pad false N*N)^7 := by
  have z : pad false N*N = (4*N)^6 := by simp [pad];ring
  rw [z,← pow_mul]
  by_cases a : N = 0
  · subst N
    simp at b
    simp [b]
  exact (Nat.pow_le_pow_left b 40).trans (Nat.pow_le_pow_right (by omega) (by decide))

def dim (d : Plan ε (Axes T I) K) := pad d.ties d.N * d.N
def bound (d : Plan ε (Axes T I) K) (M : ℕ) := pad d.ties d.N * M

structure Room (d : Plan ε (Axes T I) K) (tt : Axis T) (ii : Axis I) (M : ℕ) : Prop where
  cover : d.N ≤ M^2
  budget : M^2 ≤ 4*d.N
  high : 0 < M
  space : Fintype.card (Axes T I) + 2 ≤ d.N
  terminals : tt.len ≤ d.N
  pairs : ii.len ≤ d.N

namespace Room
variable (r : Room d tt ii M)
include r

theorem pos : 0 < d.N := by have := r.space;omega
theorem len : d.axis.len+2 ≤ d.N := by rw [Axis.length_eq];exact r.space

theorem fits (a : q.goal ≤ M^2) : Fits T I (dim d) (bound d M) q.goal (2*q.root) := by
  have t := pad_ge d.ties r.pos
  have k : 4*d.N ≤ dim d := Nat.mul_le_mul_right _ t
  refine ⟨(pow_pos q.pos 2).trans_le q.small,a.trans (r.budget.trans k),?_,?_,q.cover⟩
  · have z := r.terminals
    rw [Axis.length_eq] at z
    have v := r.space
    omega
  unfold bound dim
  rw [mul_pow]
  exact Nat.mul_le_mul (Nat.le_self_pow (by decide : 2 ≠ 0) _) r.cover

theorem permits_all (a : q.goal ≤ M^2) (m : Axes T I → Axes T I) :
    permits d (dim d) q.goal m := by
  intro F x L Y e b s t
  subst m
  unfold dim Plan.high
  unfold Plan.high at t
  cases u : d.ties with
  | false =>
    rw [u] at t
    exact Or.inl ⟨pad_pow (a.trans r.budget),ordered b s t (all_large (.inl rfl) _)⟩
  | true =>
    rw [u] at t
    by_cases h : q.goal^40 ≤ (4*d.N)^7
    · exact Or.inl ⟨h,ordered b s t (all_large (.inr h) _)⟩
    exact at_range s r.pos (by have := r.space;omega) (lt_of_not_ge h) _

end Room

end
end FastLDMI.Platter
