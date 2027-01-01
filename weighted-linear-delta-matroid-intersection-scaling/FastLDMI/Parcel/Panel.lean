import FastLDMI.Parcel.Rows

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

def byGroup (T : MM.Seed) (w : Axis W) (z : ℕ) (l : List V)
    (s : List (List (Term V W K))) (A : Matrix V W K) := roll s ref A (shuttle T w z l)

theorem byGroup_ok (f : Engine T K z d β) (e : l.length ≤ z) (u : l.Nodup)
    {s : List (List (Term V W K))} (p : ∀ b ∈ s, b.length ≤ d)
    (w : Axis W) (A : Matrix V W K) (i : W) (j : V) :
    (byGroup T w z l s A).val j i =
      A j i + if j ∈ l then effects s.flatten i j else 0 := by
  induction s with
  | nil => simp [byGroup,roll]
  | cons b s ih =>
    change (shuttle T w z l b (byGroup T w z l s A).val).val j i = _
    rw [shuttle_ok f e (p b (.head _)) u,ih (fun b g => p b (.tail _ g)),List.flatten_cons]
    by_cases h : j ∈ l
    · simp only [if_pos h,effects,List.map_append,List.sum_append,add_apply]
      abel
    simp [h]

def panel (T : MM.Seed) (w : Axis W) (d z : ℕ) (l : List V)
    (L : List (Term V W K)) (A : Matrix V W K) := do
  let u ← chunks d L
  byGroup T w z l u A

theorem panel_ok (f : Engine T K z d β) (e : l.length ≤ z) (u : l.Nodup)
    (w : Axis W) (L : List (Term V W K)) (A : Matrix V W K) (i : W) (j : V) :
    (panel T w d z l L A).val j i = A j i + if j ∈ l then effects L i j else 0 := by
  have y := groups L f.pos
  rw [panel,bind_val,byGroup_ok f e u y.bound,y.flat]

theorem panel_budget (x : 0 < β) (y : 0 < d) (p : d^2 ≤ m) (g : d*t ≤ a+d) :
    25+50*a+1+(3+t*(7+(1500+4*β)*m*d^2)) ≤ 1800*β*m*d*(a+d) := by
  have h : 1 ≤ m := (Nat.one_le_pow _ _ y).trans p
  have i : 1 ≤ β*m*d := Nat.mul_pos (Nat.mul_pos x h) y
  have u : a+d ≤ β*m*d*(a+d) := Nat.le_mul_of_pos_left _ i
  have v : t ≤ a+d := (Nat.le_mul_of_pos_left _ y).trans g
  have r := Nat.mul_le_mul (Nat.mul_le_mul_right d (Nat.mul_le_mul_right m
    (show 1500+4*β ≤ 1504*β by omega))) g
  nlinarith only [y,u,v,r,Nat.zero_le a]

theorem panel_le (f : Engine T K (d^2) d β) (e : l.length ≤ d^2) (x : 0 < β)
    (p : d^2 ≤ m) (u : w.len ≤ 3*m) (L : List (Term V W K)) (A : Matrix V W K) :
    (panel T w d (d^2) l L A).time ≤ 1800*β*m*d*(L.length+d) := by
  have g := groups L f.pos
  rw [panel,bind_time,byGroup]
  exact (Nat.add_le_add (Nat.add_le_add_right (chunks_le ..) _)
    (roll_on _ _ _ (fun i k => shuttle_le f e (g.bound _ k) p u))).trans
      (panel_budget x f.pos p g.cost)


end
end FastLDMI.Parcel
