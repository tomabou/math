import FastLDMI.Shade.Threshold

open Matrix Finset Sum
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Shade
open Arbor Polar Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {D J : Finset V} {R S : Rep V K} {T : Table V K} {r s : U} {A : Matrix V V K}
open Small Isle
variable {τ : Twig V K} {t n B : ℕ} {d : Motion.Decision V K}
open Stability
open Motion
variable {F : V → Answer V K} {Z : V → Matrix V V K} {z : Answer V K}
open Unroll
variable {s v w : List (Stamp V K)} {c : Stamp V K} {r r' : List (Event V K)}
  {X Y Z₁ : Stripe V K} {o : Event V K} {φ : Finset V → Bool}

theorem exclude (x : Ordered i (s ++ w)) (y : Ordered i (v ++ w))
    (a : Calibrated i s.length (s ++ w) φ) : ∀ c ∈ v, φ c.scope = false := by
  intro c p
  have r := y.on c (List.mem_append_left _ p)
  apply Bool.eq_false_iff.mpr
  rw [ne_eq,a _ r,not_lt]
  cases w with
  | nil => simp only [List.append_nil]; exact List.countP_le_length
  | cons d w => exact upper_bound x.nest ((List.pairwise_append.mp y.nest).2.2 c p d
      (List.mem_cons_self ..))

theorem residual (x : Ordered i (s ++ w))
    (a : Calibrated i s.length (s ++ w) φ) : remain φ w = 0 := by
  apply List.countP_eq_zero.mpr
  intro d q
  have r := x.on d (List.mem_append_right _ q)
  have k : φ d.scope = true := by
    rw [a _ r]
    cases w with
    | nil => simp at q
    | cons e u =>
      apply lower_bound x.nest
      rcases List.mem_cons.mp q with h|p
      · rw [h]
      exact ((List.pairwise_cons.mp (List.pairwise_append.mp x.nest).2.1).1 d p).1
  simp [k]

structure Agreement (R : ℕ) (φ : Finset V → Bool) (s v : List (Stamp V K)) : Prop where
  same : selected φ s = selected φ v
  old : remain φ s ≤ R
  new : remain φ v ≤ 2*R

theorem matched_suffix (x : Ordered i (s ++ w)) (y : Ordered i (v ++ w))
    (a : Calibrated i s.length (s ++ w) φ) (b : v.length ≤ 2*s.length) :
    Agreement s.length φ (s ++ w) (v ++ w) := by
  obtain ⟨e,j⟩ := prefix_off (v:=w) (exclude x x a)
  obtain ⟨f,k⟩ := prefix_off (v:=w) (exclude x y a)
  have := residual x a
  exact ⟨e.trans f.symm,by omega,by omega⟩

theorem align {R : ℕ} (x : Ordered i s) (y : Ordered i v)
    (a : Calibrated i R s φ) (b : Close R s v) :
    Agreement R φ s v := by
  obtain ⟨j,k,h⟩ := b.aligned
  by_cases g : R ≤ s.length
  · have d : s.take R ++ s.drop R = s := List.take_append_drop ..
    have z : v.take j ++ s.drop R = v := by rw [h,List.take_append_drop]
    have p : (s.take R).length = R := by simp [g]
    have w := matched_suffix (s:=s.take R) (v:=v.take j) (w:=s.drop R)
      (i:=i) (φ:=φ) (by rw [d]; exact x) (by rw [z]; exact y) (by rw [d,p]; exact a)
      (by rw [p,List.length_take];omega)
    rw [d,z,p] at w
    exact w
  have m : ∀ c ∈ s, φ c.scope = false := by
    intro c t; apply Bool.eq_false_iff.mpr
    rw [ne_eq,a _ (x.on _ t),not_lt]
    exact List.countP_le_length.trans (by omega)
  have d : ∀ c ∈ v, φ c.scope = false := by
    intro c t; apply Bool.eq_false_iff.mpr
    rw [ne_eq,a _ (y.on _ t),not_lt]
    exact List.countP_le_length.trans (by omega)
  have t := congrArg List.length h
  simp only [List.length_drop] at t
  have e := (prefix_off (v:=[]) m).1
  have f := (prefix_off (v:=[]) d).1
  simp only [List.append_nil] at e f
  exact ⟨e.trans f.symm,List.countP_le_length.trans (by omega),
    List.countP_le_length.trans (by omega)⟩


end
end FastLDMI.Shade
