import FastLDMI.Thaw.Rare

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

open Batched

def flush (T : MM.Seed) (z : ℕ) (l : List V) (s : List (List (Term V V K)))
    (A : Matrix V V K) := roll s ref A (fun L => Parcel.block T z l L l)

theorem flush_val (f : Engine T K z d β) (e : r₀.length ≤ z) (u : r₀.Nodup)
    {s : List (List (Term V V K))} (p : ∀ b ∈ s, b.length ≤ d)
    (A : Matrix V V K) (i j : V) :
    (flush T z r₀ s A).val i j =
      A i j + if i ∈ r₀ ∧ j ∈ r₀ then effects s.flatten j i else 0 := by
  induction s with
  | nil => simp [flush,roll]
  | cons b s ih =>
    change (Parcel.block T z r₀ b r₀ (flush T z r₀ s A).val).val i j = _
    rw [block_ok f e e (p b (.head _)) u u _ _ _,ih (fun _ x => p _ (.tail _ x)),List.flatten_cons]
    by_cases x : i ∈ r₀
    · by_cases y : j ∈ r₀
      · simp [x,y,effects];abel
      simp [x,y]
    simp [x]

def applySquare (T : MM.Seed) (v : Axis V) (d : ℕ) (C : Finset V)
    (L : List (Term V V K)) (A : Matrix V V K) := do
  let z ← External.sq d
  let l ← collect v C
  let s ← chunks d L
  flush T z l s A

open Small.Code

theorem square_val (f : Engine T K (d^2) d β) (e : C.card ≤ d^2) (v : Axis V)
    (L : List (Term V V K)) (A : Matrix V V K) (i j : V) :
    (applySquare T v d C L A).val i j =
      A i j + if i ∈ C ∧ j ∈ C then effects L j i else 0 := by
  have b (i : V) : i ∈ listing v C ↔ i ∈ C := by
    rw [← List.mem_toFinset,toFin]
  have p := groups L f.pos
  simp only [applySquare,bind_val,External.sq_val]
  exact (flush_val f ((len v C).le.trans e) (uniq v C) p.bound A i j).trans
    (by simp only [p.flat,b])

theorem square_le (f : Engine T K (d^2) d β) (e : C.card ≤ d^2) (v : Axis V)
    (L : List (Term V V K)) (A : Matrix V V K) :
    (applySquare T v d C L A).time ≤ 50 + v.len*27 + 50*L.length +
      (chunks d L).val.length*(7+(300+β)*(d^2)^2) := by
  have u := groups L f.pos
  have x := (len v C).le.trans e
  have h := roll_on (chunks d L).val A (fun l => Parcel.block T (d^2) (listing v C) l (listing v C))
    (fun _ z => block_le f x x (u.bound _ z))
  unfold listing at h
  simp only [applySquare,bind_time,bind_val,External.sq_le,External.sq_val,flush]
  have m := collect_le v C
  have p := chunks_le d L
  omega

end
end FastLDMI.Thaw
