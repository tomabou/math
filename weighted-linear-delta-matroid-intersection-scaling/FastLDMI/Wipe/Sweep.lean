import FastLDMI.Wipe.Kernels

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Wipe
open Arbor Polar Unroll Shear Pulse Parcel Spool
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] {C U D : Finset V} {i j : V} {A : Matrix V W K}
  {a n d k t z m h l β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {P : Input V K} {s : Fin k → Event V K} {o : Event V K} 
  {r : List (Event V K)} {q q' : V → ℤ} {f g : ℤ → ℕ} {x y : ℤ}
  {M R p : ℕ} {Z : List (Move V K)} {b : Bool} {u : Fin k} {w₀ : Unroll.Path P U s}
open Ridge Crossing Scant Peel
variable {J : Finset (Fin k)} {c : Fin k → ℕ}
variable {H B G : Finset (Fin k)} {α γ ρ : Fin k}
variable {B₀ A₀ : Matrix V V K} {L : List (Term V V K)} {δ ω : V → K} {r₀ : List V}
open Thaw
variable (j₀ : Item V K) (xs : List (Item V K)) (v₁ : Axis V) (D₀ : Finset V)
  (l₀ h₀ : ℕ) (r₁ : List (Event V K))
variable (w₁ : Axis W) (A₁ : Matrix V W K) (C₀ : Finset V) (b₀ : Bool) (q₀ : V → ℤ)
  (A₂ : Matrix V V K) (T₀ : MM.Seed) (a₀ M₀ n₀ : ℕ)
variable [DecidableEq K]

theorem after_pick {S : Type} (u w : Item V K → List (Event V K) → List (Item V K) → Pulse S)
    (h : ∀ y p q, u (item y) (p.map erase) (q.map item) = w y p q) :
    (do let z ← sift (item j₀) (xs.map item)
        let r ← fst z
        let y ← snd z
        let a ← fst (item j₀)
        let o ← snd (item j₀)
        u (a,o) r y) =
      (do let z ← sift j₀ xs
          let r ← fst z
          let y ← snd z
          let a ← fst j₀
          let o ← snd j₀
          w (a,o) r y) := by
  apply cross (select j₀ xs)
  intro i
  apply same <;> simp only [bind_val,bind_time,fst,snd,picks,Prod.mk.eta,h]

theorem transport (t : ℕ) :
    Peel.sweep T₀ v₁ w₁ M₀ n₀ b₀ t (xs.map item) A₁ =
      Peel.sweep T₀ v₁ w₁ M₀ n₀ b₀ t xs A₁ := by
  induction t generalizing xs A₁ with
  | zero => rfl
  | succ t ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      let loop := Peel.sweep (K:=K) T₀ v₁ w₁ M₀ n₀ b₀ t
      let g := fun (j : Item V K) r y => joinActions b₀
        (Scant.perform T₀ v₁ w₁ M₀ n₀ j.1 b₀ j.2 r) (loop y) A₁
      have w : ∀ y r q, g (item y) (r.map erase) (q.map item) = g y r q := by
        intro y r q
        have z : loop (q.map item) = loop q := funext (ih q)
        dsimp only [g,item]
        have a : Scant.perform (K:=K) T₀ v₁ w₁ M₀ n₀ y.1 b₀ (erase y.2) (r.map erase) =
            Scant.perform T₀ v₁ w₁ M₀ n₀ y.1 b₀ y.2 r := by
          funext m; rw [perform]
        rw [a,z]
      have z : phase T₀ v₁ w₁ M₀ n₀ b₀ loop ((x::xs).map item) (item x) A₁ =
          phase T₀ v₁ w₁ M₀ n₀ b₀ loop (x::xs) x A₁ :=
        after_pick x (x::xs) g g w
      rw [Peel.sweep,Peel.sweep,List.map_cons,inspect,inspect]
      simp only [List.map_cons] at z
      unfold loop at z;rw [z]

theorem descend (t : ℕ) :
    Thaw.sweep T₀ v₁ t (xs.map item) A₂ = Thaw.sweep T₀ v₁ t xs A₂ := by
  induction t generalizing xs A₂ with
  | zero => rfl
  | succ t ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      let loop := Thaw.sweep (K:=K) T₀ v₁ t
      let g := fun (j : Item V K) r y => do
        let C ← ref j.2.scope
        let B ← Thaw.chain T₀ v₁ j.1 C r A₂
        loop y B
      have w : ∀ y r q, g (item y) (r.map erase) (q.map item) = g y r q := by
        intro y r q
        have z : loop (q.map item) = loop q := funext (ih q)
        dsimp only [g,item]
        simp_rw [chain,z];rfl
      have z : Thaw.descend T₀ v₁ loop ((x::xs).map item) (item x) A₂ =
          Thaw.descend T₀ v₁ loop (x::xs) x A₂ :=
        after_pick x (x::xs) g g w
      rw [Thaw.sweep,Thaw.sweep,List.map_cons,inspect,inspect]
      simp only [List.map_cons] at z
      unfold loop at z;rw [z]

end
end FastLDMI.Wipe
