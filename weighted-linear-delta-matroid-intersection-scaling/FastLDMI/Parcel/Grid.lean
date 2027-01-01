import FastLDMI.Parcel.Disjoint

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
  {l : List V} {R : Fin m → W} {J : Fin a → V} {Y : Fin k → Term V W K}
  {M : MM.Mat K m a} {q : V → ℤ}
variable {δ : V → K} {s : List (List V)} {u : Term V W K} {f g : ℤ → ℕ} {x y : ℤ}

variable [DecidableEq K]

def line (T : MM.Seed) (w : Axis W) (d z : ℕ) (L : List (Term V W K))
    (l : List V) (A : Matrix V W K) := do
  let F ← select l L
  panel T w d z l F A

def grid (T : MM.Seed) (w : Axis W) (d z : ℕ) (L : List (Term V W K))
    (s : List (List V)) (A : Matrix V W K) := roll s ref A (line T w d z L)

theorem line_ok (f : Engine T K z d β) (e : l.length ≤ z) (u : l.Nodup)
    (w : Axis W) (L : List (Term V W K)) (A : Matrix V W K) (i : W) (j : V) :
    (line T w d z L l A).val j i = A j i + if j ∈ l then effects L i j else 0 := by
  rw [line,bind_val,panel_ok f e u]
  split
  next p => rw [select_effect l L i p]
  rfl

theorem grid_ok (f : Engine T K z d β) (e : ∀ l ∈ s, l.length ≤ z) (u : s.flatten.Nodup)
    (w : Axis W) (L : List (Term V W K)) (A : Matrix V W K) (i : W) (j : V) :
    (grid T w d z L s A).val j i =
      A j i + if j ∈ s.flatten then effects L i j else 0 := by
  induction s with
  | nil => simp [grid,roll]
  | cons l s ih =>
    rw [List.flatten_cons] at u
    obtain ⟨p,k,a⟩ := List.nodup_append.mp u
    change (line T w d z L l (grid T w d z L s A).val).val j i = _
    rw [line_ok f (e l (.head _)) p,ih (fun x g => e x (.tail _ g)) k,List.flatten_cons]
    by_cases h : j ∈ l
    · have y : j ∉ s.flatten := fun g => a _ h _ g rfl
      simp [h,y]
    simp [h]

theorem grid_le (f : Engine T K (d^2) d β) (e : ∀ l ∈ s, l.length ≤ d^2)
    (x : 0 < β) (p : d^2 ≤ m) (u : w.len ≤ 3*m) (L : List (Term V W K))
    (A : Matrix V W K) :
    (grid T w d (d^2) L s A).time ≤ 3+s.length*11+
      L.length*(s.length*29+s.flatten.length*22)+
      1800*β*m*d*(charge s L+s.length*d) := by
  induction s with
  | nil => simp [grid,roll,charge]
  | cons l s ih =>
    have k := ih (fun l r => e l (.tail _ r))
    let X := (grid T w d (d^2) L s A).val
    have a := panel_le f (e l (.head _)) x p u (select l L).val X
    have y := select_le l L
    change 4+1+1+(grid T w d (d^2) L s A).time+1+(line T w d (d^2) L l X).time ≤ _
    rw [line,bind_time,List.length_cons,List.flatten_cons,List.length_append,
      show charge (l::s) L = (select l L).val.length+charge s L from rfl]
    linarith only [a,y,k]


end
end FastLDMI.Parcel
