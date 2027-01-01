import FastLDMI.Canopy.High

/-! # Paying for the physical distances at a pointer and at a branch -/
open Sum Finset LDMI
namespace FastLDMI.Harvest
open Numeric Numeric.Entry Unroll Arbor
variable {T I K W : Type} [DecidableEq T] [DecidableEq I] [DecidableEq W] {k : ℕ}
  [Fintype T] [Fintype I] [Field K] {S : Chart T I K} {U : Finset (Axes T I)}
  {s : Fin k → Event (Axes T I) K} (d : Slot W k) (w : Unroll.Path (plant S) U s)
  {i j : I ⊕ I} {a : Fin k} {t : ℕ}
variable (C : Mat (Axes W I) K)

def here (n : ℕ) (i : I ⊕ I) := (roof d w C).atHigh (ptr d s n i)
def cash (n : ℕ) (i : I ⊕ I) := (roof d w C).q (ptr d s n i)

theorem paid (n : ℕ) (u : n ≤ k) (i : I ⊕ I) :
    (w.x n).q (inr i) + ((outTree d w).metric (loc d w n (inr i)) (here d w C n i) : ℤ)
      ≤ cash d w C n i := by
  induction n with
  | zero =>
    simp only [here,cash,ptr,site,Tree.metric_self,Nat.cast_zero,add_zero]
    exact le_rfl
  | succ n ih =>
    let a : Fin k := ⟨n,u⟩
    have v := (w.step a).hub
    by_cases r : inr i = (s a).hub
    · unfold here cash
      rw [ptr_succ d s a i,if_pos r,upper,upper_price,r]
      simp [a,Tree.metric_self]
    have h := ih (by omega)
    have f : here d w C (n+1) i = here d w C n i := by
      rw [here,ptr_succ d s a,if_neg r]; rfl
    have g : cash d w C (n+1) i = cash d w C n i := by
      rw [cash,ptr_succ d s a,if_neg r]; rfl
    rw [f,g,(w.step a).price]
    by_cases b : inr i ∈ (s a).scope
    · rw [if_pos b,if_neg r]
      have l := move d w b
      have t := dist_le (outTree d w) (loc d w (n+1) (inr i)) (loc d w n (inr i)) (here d w C n i)
      simp only [show a.val = n from rfl] at l ⊢
      omega
    rw [if_neg b,← loc_skip d w b]; exact h

theorem branch_pay (h : W) (x : Axes W I) (l : (roof d w C).coeff h x ≠ 0) :
    ((outTree d w).metric ((roof d w C).atHigh x) ((outTree d w).pos (inr h)) : ℤ)
      ≤ (roof d w C).q x + (roof d w C).lowPay h := by
  obtain ⟨a,i,rfl,rfl,z⟩ := coeff_nz d s l
  have u := (w.step a).mask z
  have b := paid d w C a.val a.isLt.le i
  have m := (w.step a).minimal z
  have p := (w.step a).length
  have g : (w.x (a.val+1)).q (s a).hub = (w.x a.val).q (s a).hub + (s a).len := by
    rw [(w.step a).price,if_pos (w.step a).hub,if_pos rfl]
  have e : (roof d w C).lowPay (d.key a) = -(w.x a.val).q (s a).hub := by
    rw [Canopy.lowPay,upper_price,g,show (roof d w C).tree = outTree d w from rfl,span]
    omega
  rw [e,Tree.metric_comm,← loc_low d w u]
  unfold cash here at b
  omega

theorem join_cost (n : ℕ) (u : n ≤ k) (i j : I ⊕ I)
    (l : loc d w n (inr i) = loc d w n (inr j)) (g : -(w.x n).q (inr i) ≤ (w.x n).q (inr j)) :
    ((outTree d w).metric (here d w C n i) (here d w C n j) : ℤ)
      ≤ cash d w C n i + cash d w C n j := by
  have b := paid d w C n u i
  have c := paid d w C n u j
  have r := dist_le (outTree d w) (here d w C n i) (loc d w n (inr j)) (here d w C n j)
  rw [l,Tree.metric_comm] at b
  omega

theorem final_cost (i j : I ⊕ I)
    (g : -(w.x k).q (inr i) ≤ (w.x k).q (inr j)) :
    ((outTree d w).metric (here d w C k i) (here d w C k j) : ℤ)
      ≤ cash d w C k i + cash d w C k j := by
  by_cases e : tone (paint w) (inr i) = tone (paint w) (inr j)
  · exact join_cost d w C k le_rfl i j (by rw [loc_final,loc_final,e]) g
  have b := paid d w C k le_rfl i
  have c := paid d w C k le_rfl j
  have r := dist_le (outTree d w) (here d w C k i) d.even (here d w C k j)
  have u := dist_le (outTree d w) d.even (loc d w k (inr i)) (here d w C k i)
  have v := dist_le (outTree d w) d.even (loc d w k (inr j)) (here d w C k j)
  rw [Tree.metric_comm _ _ d.even] at r
  rw [loc_final,last_span] at u v
  rw [loc_final] at b c
  simp only [tone,paint,ne_eq,decide_eq_decide,decide_eq_true_eq] at e b c u v
  split at u <;> split at v <;> omega

end FastLDMI.Harvest
