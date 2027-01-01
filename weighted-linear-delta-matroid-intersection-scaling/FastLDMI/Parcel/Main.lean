import FastLDMI.Parcel.Allow

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Parcel
open Shear Pulse Batched Redo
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
variable [DecidableEq K]

/-- Add delayed outer products only on the given columns. The row
coordinate is the second (inner) index of the data table. -/
def add (T : MM.Seed) (v : Axis V) (w : Axis W) (C : Finset V) (M a m : ℕ)
    (q : V → ℤ) (L : List (Term V W K)) (A : Matrix V W K) := do
  let d ← choose M a m
  let z ← External.sq d
  let s ← plan v C q z
  grid T w d z L s A

def Total (C : Finset V) (L : List (Term V W K)) (A B : Matrix V W K) :=
  ∀ j i, B j i = A j i + if j ∈ C then effects L i j else 0

theorem add_ok (F : Frame T K v w C M a m β R)
    (t : L.length ≤ R*M) (e : Spread q L f) (k : ∀ i, f i ≤ R+p)
    (A : Matrix V W K) :
    (add T v w C M a m q L A).Ensures (Total C L A)
      (21000*β*allowance M a m L.length R p) := by
  let s := (plan v C q (width M a m^2)).val
  have b : Ready q C (width M a m^2) s :=
    ready _ _ _ (Nat.one_le_pow 2 _ (le_max_left 1 _))
  apply Ensures.mono _ (F.book (F.ready_size b) L.length p)
  unfold add
  apply Pulse.fixed (choose_val F.shape) (choose_le ..)
  apply Pulse.fixed (External.sq_val _) (External.sq_le _).le
  apply after_time (plan_le ..)
  refine ⟨?_,F.effort b t e k A⟩
  intro j i
  rw [grid_ok F.engine b.width b.index.nodup]
  simp only [b.index.mem]


end
end FastLDMI.Parcel
