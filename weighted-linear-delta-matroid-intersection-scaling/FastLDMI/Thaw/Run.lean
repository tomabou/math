import FastLDMI.Thaw.Program

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Thaw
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
variable [DecidableEq K]

def Valid (T : MM.Seed) (v : Axis V) (M β R t : ℕ) (s : Fin k → Event V K)
    (J : Finset (Fin k)) := ∀ A : Matrix V V K,
  (sweep T v t (items s J) A).Ensures (fun B => B = lower (tape s J) A) (fee M β R s J)

theorem step_ok (F : Setup T K v v M β R) (w₀ : Unroll.Path P U s) (d : Peel.Convex s J)
    (e : Bounded s (R*M)) (j : J.card ≤ M^2) (y : Latest J u)
    (x : Valid T v M β R t s (J \ part s J u)) (A : Matrix V V K) :
    (descend T v (sweep T v t) (items s J) (tag (s u)) A).Ensures
      (fun B => B = lower (tape s J) A)
      (3+J.card*57 + 1 + (2+1+(2+1+(2+1+(2+1+(2+
        (rate M β R (s u).scope.card (part s J u).card + 1 +
          fee M β R s (J \ part s J u)))))))) := by
  have q := sift_le (tag (s u)) (items s J)
  rw [items_length] at q
  have p := head_ok F w₀ y d e A
  let Z := (tape s (part s J u),items s (J \ part s J u))
  rw [apart w₀ y A]
  unfold descend
  apply Pulse.fixed (sift_val s J u) q
  apply Pulse.fixed rfl (show (fst Z).time ≤ 2 from le_rfl)
  apply Pulse.fixed rfl (show (snd Z).time ≤ 2 from le_rfl)
  apply Pulse.fixed rfl (show (fst (tag (s u))).time ≤ 2 from le_rfl)
  apply Pulse.fixed rfl (show (snd (tag (s u))).time ≤ 2 from le_rfl)
  apply local_read
  exact Pulse.fixed p.1 p.2 (x _)

theorem run (F : Setup T K v v M β R) (w₀ : Unroll.Path P U s) (d : Peel.Convex s J)
    (e : Bounded s (R*M)) (j : J.card ≤ M^2) (h : J.card ≤ t) :
    Valid T v M β R t s J := by
  induction t generalizing J with
  | zero =>
    have a := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    subst J; intro A; simp [sweep,Ensures,fee,tape,lower] <;> omega
  | succ t ih =>
    rcases J.eq_empty_or_nonempty with rfl|v₀
    · intro A;simp [sweep,Ensures,fee,tape,items,lower,inspect] <;> omega
    let u := J.max' v₀
    have y : Latest J u := ⟨max'_mem ..,fun _ k => le_max' _ _ k⟩
    have i := drop_card w₀ y
    have a := ih (rest w₀ y d) (i.le.trans j) (by omega)
    intro A
    obtain ⟨x,r⟩ := step_ok F w₀ d e j y a A
    obtain ⟨xs,z⟩ := items_front s y
    rw [z] at x r
    have q := sweep_step T v t xs (tag (s u)) A
    unfold Ensures
    rw [z,q.1,q.2]
    exact ⟨x,(Nat.add_le_add_left r _).trans (cover F w₀ y j)⟩

end
end FastLDMI.Thaw
