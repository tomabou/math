import FastLDMI.TS2.Front.Sweep

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Buckets
noncomputable section
namespace Front

open MM Schur
open Pulse (ref read put tab cons roll plus test test_val test_time bind_val bind_time ref_val ref_time
  roll_val roll_le tab_val tab_le cell cell_val cell_time)
variable {V K : Type} [DecidableEq V] [Field K] [DecidableEq K]
    {n l j k m : ℕ} {L M : List V} {w : V → ℕ} {x y : V}
    {A : Matrix V (Fin n) K} {s : Seed}

variable {P Q : Picks V K n} {r : Report K m n} {e : Fin m → V}

private theorem estimate {n l a b d e c : ℕ} (p : 0 < n) (q : l ≤ n)
    (a₁ : a ≤ (190+c)*n*n) (a₂ : b ≤ (400+c)*(d-n+n)*n)
    (a₃ : d ≤ n → b ≤ 8) (a₄ : e ≤ b+a+60+50*n+13*l) :
    e ≤ (400+c)*(d+n)*n := by
  have b₁ : 1 ≤ n*n := Nat.mul_pos p p
  have b₂ : n ≤ n*n := Nat.le_mul_of_pos_left _ p
  have r : 60+50*n+13*l+8 ≤ 210*n*n := by linarith
  by_cases u : n ≤ d
  · rw [Nat.sub_add_cancel u] at a₂
    rw [Nat.mul_add,Nat.add_mul]
    have z : a + (60+50*n+13*l+8) ≤ (400+c)*n*n := by linarith
    omega
  have b₃ := a₃ (by omega)
  refine le_trans ?_ (Nat.mul_le_mul_right n (Nat.mul_le_mul_left (400+c) (Nat.le_add_left n d)))
  linarith

theorem sweep_ok {c : ℕ} (f : Fit s K n c) (u : L.Nodup)
    (g : L.Pairwise fun i j => w j ≤ w i) (h : L.length ≤ m) (A : Matrix V (Fin n) K) :
    Basis w A L (sweep s A m L).val ∧
      (sweep s A m L).time ≤ (400+c)*(L.length+n)*n := by
  have p := f.2.1
  induction m generalizing L with
  | zero =>
    have l : L = [] := List.length_eq_zero_iff.mp (by omega)
    subst L
    refine ⟨Basis.empty ..,(sweep_empty s A 0).2.trans ?_⟩
    simp only [List.length_nil,zero_add]
    exact le_trans (show 8 ≤ (400+c)*1*1 by omega) (by gcongr <;> exact p)
  | succ m ih =>
    by_cases d : L = []
    · subst L
      rw [(sweep_empty s A (m+1)).1]
      refine ⟨Basis.empty ..,(sweep_empty s A (m+1)).2.trans ?_⟩
      simp only [List.length_nil,zero_add]
      exact le_trans (show 8 ≤ (400+c)*1*1 by omega) (by gcongr <;> exact p)
    obtain ⟨v,z⟩ := ih (L:=L.drop n) u.drop g.drop
      (show (L.drop n).length ≤ m by rw [List.length_drop];omega)
    obtain ⟨r,t⟩ := sweep_step s A d m
    have len : (L.take n ++ (sweep s A m (L.drop n)).val.map Prod.fst).length ≤ 2*n := by
      rw [List.length_append,List.length_map,List.length_take]
      have := v.count
      omega
    have h := (v.earlier.append_left (L.take n))
    rw [List.take_append_drop] at h
    obtain ⟨k,l⟩ := one_ok f (u.sublist h) (g.sublist h) len A
    refine ⟨?_,estimate p v.count l ?_ ?_ t⟩
    · rw [r]
      simpa only [List.take_append_drop] using v.combine k
    · rw [List.length_drop] at z
      exact z
    intro a
    rw [List.drop_eq_nil_of_le a]
    exact (sweep_empty ..).2

end Front

end
end FastLDMI.TS2
