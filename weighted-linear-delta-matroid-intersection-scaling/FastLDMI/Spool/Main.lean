import FastLDMI.Spool.Budget

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Spool
open Shear Pulse Parcel
noncomputable section
variable {V K W U α : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] [DecidableEq U]
  {C : Finset V} {i : W} {j : V} {A : Matrix V W K} {E : Matrix W V K}
  {a n d k t z m b h β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {G : MM.Kernels} {L : List (Term V W K)} {r : List W}
  {l : List V} {J : Fin a → V} {Y : Fin k → Term V W K}
  {q : V → ℤ}
variable {δ : V → K} {s : List (List V)} {u : Term V W K} {f g : ℤ → ℕ} {x y : ℤ}
variable {M D R p : ℕ}
variable {H : Matrix V W K} {o : V} {q' : V → ℤ} {c : W → K}
variable [DecidableEq K]
variable {S : State V W K} {Z : List (Move V K)} {e : Move V K}

def run (T : MM.Seed) (v : Axis V) (w : Axis W) (C : Finset V) (M a m : ℕ)
    (q : V → ℤ) (A : Matrix V W K) (Z : List (Move V K)) := do
  let S ← stack v w A Z
  let B ← fst S
  let L ← snd S
  Parcel.add T v w C M a m q L B

/-- Batched action of an entire chain. Bounds on the interval overlap
enter only in the proof. The program reads the final adjusted prices. -/
theorem run_ok (F : Frame T K v w C M a m β R) (b : Z.length ≤ R*M)
    (y : Chain C Z q f) (t : ∀ i, f i ≤ R+p) (A : Matrix V W K) :
    (run T v w C M a m q A Z).Ensures (fun B => Bᵀ = Aᵀ * product Z)
      (charge M a m β R p Z.length) := by
  let S := (stack v w A Z).val
  have s : S.2.length = Z.length := stack_count .. 
  obtain ⟨d,e⟩ := stack_ok y v w A
  unfold run
  apply after_le (le_refl _) (overall F b y t A)
  apply Pulse.fixed (show (fst S).val = S.1 from rfl) (show (fst S).time ≤ 2 from le_rfl)
  apply Pulse.fixed (show (snd S).val = S.2 from rfl) (show (snd S).time ≤ 2 from le_rfl)
  have r := Parcel.add_ok F (s.le.trans b) d t S.1
  rw [s] at r
  apply r.post
  intro B k
  rw [← stack_val v w A Z]
  ext i j
  rw [actual,add_apply,transpose_apply,k]
  by_cases u : j ∈ C
  · rw [if_pos u];rfl
  rw [if_neg u,clean_effect e j u i];rfl


end
end FastLDMI.Spool
