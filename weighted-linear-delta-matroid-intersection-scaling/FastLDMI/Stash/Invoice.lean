import FastLDMI.Stash.Lane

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


def invoice (M : ℕ) (s : Fin k → Event V K) (c : Fin k → ℕ) (j : Fin k) :=
  (5*M^3 / (s j).scope.card + 1) * c j

omit [Fintype V] [DecidableEq V] [Field K] in
theorem invoice_lo (h : 0 < (s j₀).scope.card) (b : (s j₀).scope.card ≤ a) (M : ℕ) :
    5*M^3*c j₀ ≤ a * invoice M s c j₀ := by
  rw [invoice,← mul_assoc]
  apply Nat.mul_le_mul_right
  refine le_trans ?_ (Nat.mul_le_mul_right _ b)
  rw [mul_comm (s j₀).scope.card,add_mul,one_mul]
  exact (Nat.lt_div_mul_add h).le

theorem from_lane (d : Ready D M a (lane s i m₀ m₁)) (e : j₀ ∈ window s i m₀ m₁) :
    M < (s j₀).scope.card ∧ (s j₀).scope.card ≤ a ∧ Mark s D j₀ := by
  have r : snap (s j₀) ∈ lane s i m₀ m₁ :=
    List.mem_map_of_mem (List.mem_map_of_mem (by simpa using e :
      j₀ ∈ (window s i m₀ m₁).sort (· ≥ ·)))
  obtain ⟨t,b,y⟩ := d _ r
  exact ⟨t,b,by rw [Mark,inter_comm];exact y⟩

theorem due (g : Path P C s) (w : Width s D c)
    (d : Ready D M a (lane s i m₀ m₁)) (b : m₀ ≤ m₁) (e : m₁ ≤ k) (p : ℤ) :
    M^3*(heat (lane s i m₀ m₁) p - 4) ≤
      a * ∑ j ∈ window s i m₀ m₁, invoice M s c j := by
  rw [heat_lane g b e]
  have t := w i (p+across s i m₁) m₀ m₁ b e (fun _ h => (from_lane d h).2.2)
  refine (Nat.mul_le_mul_left (M^3) (show load s i (window s i m₀ m₁)
    (across s i m₁) p - 4 ≤ 5*∑ j ∈ window s i m₀ m₁, c j from by unfold load;omega)).trans ?_
  rw [← mul_assoc,mul_comm _ 5,mul_sum,mul_sum]
  exact sum_le_sum fun _ h => invoice_lo (by have := (from_lane d h).1; omega)
    (from_lane d h).2.1 _

theorem bisect (b : m₀ ≤ t) (e : t ≤ m₁) (g : Fin k → ℕ) :
    ∑ j ∈ window s i m₀ m₁, g j =
    (∑ j ∈ window s i t m₁, g j) + ∑ j ∈ window s i m₀ t, g j := by
  have v : Disjoint (window s i t m₁) (window s i m₀ t) :=
    disjoint_left.mpr (by simp only [mem_window_iff]; grind)
  rw [← sum_union v]
  exact sum_congr (by ext; simp only [mem_window_iff,mem_union];grind) fun _ _ => rfl

theorem bill (g : Path P C s) (w : Width s D c)
    (u : Demand D M X n) (d : lane s i m₀ m₁ = X) (b : m₀ ≤ m₁) (e : m₁ ≤ k) :
    n ≤ ∑ j ∈ window s i m₀ m₁, invoice M s c j := by
  induction u generalizing m₀ m₁ with
  | nil => exact Nat.zero_le _
  | @skip o r n tail ih =>
    obtain ⟨t,j,l,_,f⟩ := dissect b e (show lane s i m₀ m₁ = [o]++r from d)
    rw [bisect j l]
    exact (ih f.symm j (l.trans e)).trans (Nat.le_add_left ..)
  | @claim X Y n a z p pos ok r u ih =>
    obtain ⟨t,j,l,rfl,f⟩ := dissect b e d
    rw [bisect j l]
    exact Nat.add_le_add (Nat.le_of_mul_le_mul_left (r.trans (due g w ok l e p)) pos)
      (ih f.symm j (l.trans e))


end
end FastLDMI.Stash
