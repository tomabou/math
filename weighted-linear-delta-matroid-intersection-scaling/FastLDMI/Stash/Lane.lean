import FastLDMI.Stash.Debt

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Stash
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u v : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {w : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {r : V → Twig V K} {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Crossing
variable {X Y Z : List (Trace V)} {e : Trace V}
open Ridge
variable {j₀ : Fin k} {c : Fin k → ℕ} {m₀ m₁ : ℕ}


def lane (s : Fin k → Event V K) (i : V) (l u : ℕ) :=
  (Ridge.tape s (window s i l u)).map snap

theorem lane_zero (s : Fin k → Event V K) (i : V) (m : ℕ) :
    lane s i m m = [] := by
  rw [lane,show window s i m m = ∅ by ext; simp;omega]
  simp [Ridge.tape]

theorem lane_step (d : m ≤ j₀.val) :
    lane s i m (j₀.val+1) =
      if i ∈ (s j₀).scope then snap (s j₀)::lane s i m j₀.val else lane s i m j₀.val := by
  rw [lane,win_step d]
  split
  · rw [tape_cons (fun _ g => win_prev g),List.map_cons]; rfl
  rfl

theorem dissect (e : m₀ ≤ m₁) (d : m₁ ≤ k) (b : lane s i m₀ m₁ = X++Y) :
    ∃ t, m₀ ≤ t ∧ t ≤ m₁ ∧ X = lane s i t m₁ ∧ Y = lane s i m₀ t := by
  induction m₁,e using Nat.le_induction generalizing X with
  | base =>
    rw [lane_zero,eq_comm,List.append_eq_nil_iff] at b
    exact ⟨_,le_rfl,le_rfl,by rw [b.1,lane_zero],by rw [b.2,lane_zero]⟩
  | succ m₁ e ih =>
    let z : Fin k := ⟨m₁,d⟩
    cases X with
    | nil =>
      rw [List.nil_append] at b
      exact ⟨m₁+1,by omega,le_rfl,(lane_zero ..).symm,b.symm⟩
    | cons o X =>
      rw [lane_step (j₀:=z) e,List.cons_append] at b
      split at b
      next w =>
        obtain ⟨u,h⟩ := List.cons.inj b
        obtain ⟨t,r,a,p,q⟩ := ih (by omega) h
        exact ⟨t,r,by omega,by rw [lane_step (j₀:=z) a,if_pos w,p,u],q⟩
      next w =>
        obtain ⟨t,r,a,p,q⟩ := ih (X:=o::X) (by omega) b
        exact ⟨t,r,by omega,by rw [lane_step (j₀:=z) a,if_neg w,p],q⟩

theorem heat_lane (g : Path P C s) (e : m₀ ≤ m₁) (d : m₁ ≤ k) (p : ℤ) :
    heat (lane s i m₀ m₁) p = load s i (window s i m₀ m₁) (across s i m₁) p := by
  induction m₁,e using Nat.le_induction generalizing p with
  | base =>
    rw [lane_zero,show window s i m₀ m₀ = ∅ by ext; simp;omega]
    simp [heat,load,overlap]
  | succ m₁ e ih =>
    let z : Fin k := ⟨m₁,d⟩
    rw [lane_step (j₀:=z) e,win_step (u:=z) e,across_step s i z]
    split
    next b =>
      rw [load_insert (fun a => Nat.lt_irrefl _ (win_prev a)),heat,ih (by omega)]
      have r := Crossing.positive (w:=g) z
      congr 1
      · unfold Parcel.bill Crossing.start snap
        dsimp only
        split <;> split <;> first | rfl | omega
      simp only [snap,load]
      rw [show p+(s z).len+↑(across s i m₁) =
        p+↑(across s i m₁+(s z).len.toNat) by omega]
    next b => rw [add_zero]; exact ih (by omega) _


end
end FastLDMI.Stash
