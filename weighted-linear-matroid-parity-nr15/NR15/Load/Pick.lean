import NR15.Batch.Layer
import NR15.Matrix.Tiles
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP

open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}

open Run.Flow 
open Root.Bands (Tiles count Box)
open OAI.LinearAlgebra.MatrixExponent.Rectangle (U)
namespace Batch
variable {P₀ : Type} {B : ℕ} {m₀ : Msg F} {l₀ l₁ : List (Msg F)}
  {cfg : Params} {buf : Mem (Msg F)} {fuel : P₀}
  {ρ K ε W : ℝ} {dims : ℕ × ℕ × ℕ × ℕ}


/-- Packed column addresses and the inverse map to each pending request. -/
abbrev Pick := ℕ × Mem ℕ × Mem ℕ

def wants (b : Bool) (m : Msg F) := decide (op m = 8) && decide (inkAt m = b)

def update (b : Bool) (m : Msg F) (i : ℕ) (p : Pick) :=
  if wants b m then
    (p.1+1,store p.2.1 p.1 (addr m),store p.2.2 i p.1)
  else p

def pick (b : Bool) (d : Mem (Msg F)) : ℕ → Pick
  | 0 => (0,fun _ => 0,fun _ => 0)
  | n+1 => update b (d n) n (pick b d n)

theorem picked (h : i < n) (u : wants β (buf i) = true) :
    (pick β buf n).2.2 i < (pick β buf n).1 ∧
    (pick β buf n).2.1 ((pick β buf n).2.2 i) = addr (buf i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pick]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|l
    · simp [update,u]
    obtain ⟨x,y⟩ := ih l
    rw [update];split
    · dsimp only
      rw [store_other _ _ l.ne,store_other _ _ x.ne]
      exact ⟨Nat.lt_succ_of_lt x,y⟩
    exact ⟨x,y⟩

def rate (cfg : Params) (ρ : ℝ) (m : Msg F) :=
  if op m = 8 then delay cfg (inkAt m) * ρ else 0

theorem rate_nonneg (h : 0 ≤ ρ) (cfg : Params) (m : Msg F) :
    0 ≤ rate cfg ρ m := by unfold rate;split <;> positivity

theorem count_le (r : 0 ≤ ρ) (p : Shows buf l₀) (β : Bool) :
    (pick β buf l₀.length).1 * ((delay cfg β:ℝ) * ρ) ≤ load (rate cfg ρ) l₀ := by
  induction l₀ using List.reverseRecOn with
  | nil => simp [pick,load]
  | append_singleton l a ih =>
    have v : Shows buf l := fun i h => by
      rw [p i (by simp;omega),List.getElem_append_left h]
    have t : buf l.length = a := by rw [p _ (by simp)];simp
    have w := ih v
    rw [List.length_append,List.length_singleton,pick,t,update]
    simp only [load,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton] at w ⊢
    split
    next y =>
      obtain ⟨e,z⟩ := Bool.and_eq_true_iff.mp y
      rw [rate,ite_eq_left (of_decide_eq_true e),of_decide_eq_true z]
      dsimp only;push_cast;linarith
    exact w.trans (le_add_of_nonneg_right (rate_nonneg r _ _))

theorem quick_pick :
    Quick F (fun a : ℕ × Bool × Mem (Msg F) => a.1)
      (fun a => pick a.2.1 a.2.2 a.1) := by
  have t : Fixed F (fun x : ((ℕ × Bool × Mem (Msg F)) × ℕ) × Pick =>
      update x.1.1.2.1 (x.1.1.2.2 x.1.2) x.1.2 x.2) := by circuit
  let e := fun x : ℕ × Bool × Mem (Msg F) => x.1
  refine Paid.loop (s:=fun x => pick x.2.1 x.2.2) (n:=e) (U:=fun _ => 1) (Quick.unit e)
    (fun _ => le_rfl) 1 (by intro i;push_cast;linarith)
    (Fixed.var.fst.paid _ (Quick.unit e))
    ((show Fixed F (fun _ : ℕ × Bool × Mem (Msg F) => ((0,fun _ : ℕ => 0,fun _ : ℕ => 0) : Pick)) by circuit).paid _ (Quick.unit e)) ?_
  exact t.paid _ (fun _ => le_rfl)

end Batch
end NR15.WP
