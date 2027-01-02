import NR15.Root.Catalog

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Index
open NR53 NR15.DP NR15.Run Finset Flag.Symbol

namespace Job
variable {F α β γ δ : Type} [Field F] [DecidableEq F] {x x₁ : α} {y : β} {z : γ}
  {m n p q : ℕ} {A : Job F α β} {B : Job F β γ}


abbrev Body (F α β : Type) [Field F] [DecidableEq F] := Job F ((α × ℕ) × β) β
abbrev Round (α β : Type) := (α × ℕ) × ℕ × β

def work (T : Body F α β) : Job F (Round α β) (Round α β) :=
  (T.along (fun r => ((r.1.1,r.2.1),r.2.2)) (by circuit)).seq
    (step (fun r => (r.1.1,r.1.2.1+1,r.2)) (by circuit))

def cycle (T : Body F α β) : Body F α β :=
  (step (fun r => ((r.1,0,r.2),r.1.2)) (by circuit)).seq <|
    ((work T).loop (fun s => decide (s.2.1 < s.1.2)) (by circuit)).seq
      (step (fun s => s.2.2) (by circuit))

inductive Trace (T : Body F α β) (x : α) (s : β) : ℕ → β → ℕ → Prop where
  | nil : Trace T x s 0 s 1
  | push {y z : β} {k m n : ℕ} (a : Trace T x s k y m) (b : T.Runs ((x,k),y) z n) :
    Trace T x s (k+1) z (m+n)

variable {T : Body F α β} {s : β}

theorem Trace.rep (e : Trace T x s m y p) (w : m ≤ n) :
    ∃ t, Path (work T) (fun r => decide (r.2.1 < r.1.2)) ((x,n),0,s) ((x,n),m,y) t m ∧
      t+1 = p := by
  induction e with
  | nil => exact ⟨_,.nil _,rfl⟩
  | @push y z k a b e u ih =>
    obtain ⟨t,p,rfl⟩ := ih (by omega)
    have q : (work T).Runs ((x,n),k,y) ((x,n),k+1,z) b :=
      ⟨(((x,n),k,y),z),⟨rfl,u⟩,⟨rfl,T.pos u⟩⟩
    exact ⟨_,p.append (.single (decide_eq_true w) q),by omega⟩

theorem Trace.run (e : Trace T x s m y p) :
    (cycle T).Runs ((x,m),s) y p := by
  obtain ⟨t,u,rfl⟩ := e.rep le_rfl
  exact ⟨_,⟨rfl,Nat.succ_pos _⟩,((x,m),m,y),
    ⟨decide_eq_false (lt_irrefl _),_,_,u,le_rfl,le_rfl⟩,⟨rfl,Nat.succ_pos _⟩⟩

theorem paid {ι : Type*} {a : ι → α} {b : ι → β} {T : ι → ℝ}
    (u : ∀ i, ∃ n, A.Runs (a i) (b i) n ∧ (n:ℝ) ≤ T i) : Paid F a b T :=
  A.pay.paid u
end Job

end NR15.Root.Index
