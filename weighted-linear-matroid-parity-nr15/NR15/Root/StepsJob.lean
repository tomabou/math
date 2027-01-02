import NR15.Root.Job

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Index
open NR53 NR15.DP NR15.Run Finset Flag.Symbol

namespace Job
variable {F α β γ δ : Type} [Field F] [DecidableEq F] {x x₁ : α} {y : β} {z : γ}
  {m n p q : ℕ} {A : Job F α β} {B : Job F β γ}


inductive Path (A : Job F α α) (test : α → Bool) : α → α → ℕ → ℕ → Prop where
  | nil (x : α) : Path A test x x 0 0
  | more {x y z : α} {m n k : ℕ}
      (u : test x = true) (v : A.Runs x y m) (p : Path A test y z n k) :
      Path A test x z (m+n) (k+1)

variable {P : Job F α α} {t : α → Bool} {x₂ : α} {k l : ℕ}

theorem Path.single (a : t x = true) (h : P.Runs x x₁ n) :
    Path P t x x₁ n 1 := by simpa using more a h (.nil x₁)

theorem Path.append (a : Path P t x x₁ n k) (b : Path P t x₁ x₂ m l) :
    Path P t x x₂ (n+m) (k+l) := by
  induction a with
  | nil => simpa
  | more q v _ ih => simpa only [add_assoc,add_comm,add_left_comm] using more q v (ih b)

def hop (P : Job F α α) (test : α → Bool) : Row α α :=
  fun x y b => test x = true ∧ ∃ n, P.Runs x y n ∧ (n:ℝ) ≤ b

theorem Path.walk (a : Path P t x x₁ n k) : Run.Walk (hop P t) x x₁ n k := by
  induction a with
  | nil => rw [Nat.cast_zero]; exact .nil _
  | @more x y z m n k h u _ ih =>
    rw [Nat.cast_add]; exact .cons ⟨h,m,u,le_rfl⟩ ih

def loop (P : Job F α α) (t : α → Bool) (ft : Fixed F t) : Job F (α × ℕ) α where
  Runs x y b := t y = false ∧ ∃ n k, Path P t x.1 y n k ∧ k ≤ x.2 ∧ n+1 ≤ b
  pos := by rintro _ _ _ ⟨_,_,_,_,_,u⟩; omega
  mono := by rintro _ _ _ _ ⟨e,n,k,h,u,v⟩ r; exact ⟨e,n,k,h,u,v.trans r⟩
  pay := by
    have a : Bill F (hop P t) := P.pay.weaken 1 fun h =>
      ⟨_,h.2,by simp⟩
    apply (a.stop ft (fun h => ⟨h.1,?_⟩)).weaken 1
    · rintro x y b ⟨p,⟨e,n,k,h,u,v⟩,r⟩
      exact ⟨b,⟨_,_,h.walk,u,e,le_trans (by exact_mod_cast v) r⟩,by simp⟩
    obtain ⟨_,s,q⟩ := h.2
    exact le_trans (by exact_mod_cast P.pos s) q

theorem along_run {f : α → β} {h : Fixed F f} (u : B.Runs (f x) z m) :
    (B.along f h).Runs x (x,z) m := ⟨rfl,u⟩

theorem step_run {f : α → β} {h : Fixed F f} (u : 0 < n) :
    (step f h).Runs x (f x) n := ⟨rfl,u⟩

theorem branch_true {A B : Job F α β} {ft : Fixed F t} (a : t x = true) (h : A.Runs x y n) :
    (toggle t ft A B).Runs x y n := by simpa only [toggle,a,ite_true]

theorem branch_false {A B : Job F α β} {ft : Fixed F t} (a : t x = false) (h : B.Runs x y n) :
    (toggle t ft A B).Runs x y n := by simpa only [toggle,a,Bool.false_eq_true,ite_false]
end Job

end NR15.Root.Index
