import NR15.Flag.Cascade
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Cascade
open NR53 NR15.Run NR15.Run.Flow
variable {F X : Type} [Field F] [DecidableEq F]
    {o t n k l r : ℕ} {G G' : Grid F} {x y z : X} {a b c d : ℝ}
variable {s : List (Frame F)} {i : Frame F} {p q : State F X}
    {f : Act F X} {g : Update F X}


theorem Solve.path (h : Solve f g ((o,t,G),x) y a) (s : List (Frame F)) :
    ∃ b k, NR15.Run.Walk (Step f g) (stack x (call o t G::s)) (stack y s) b k ∧
      k+2 ≤ 3*t+3 ∧ b ≤ a := by
  suffices u : ∀ {w : Call F × X} {y a}, Solve f g w y a → ∀ s,
      ∃ b k, NR15.Run.Walk (Step f g) (stack w.2 ((false,w.1)::s)) (stack y s) b k ∧
        (if w.1.2.1 = 0 then k ≤ 1 else k+2 ≤ 3*w.1.2.1) ∧ b ≤ a by
    obtain ⟨b,k,p,m,v⟩ := u h s
    exact ⟨b,k,p,by dsimp only at m;split at m <;> omega,v⟩
  intro w y a h
  induction h with
  | nil o G x h =>
    intro s
    exact ⟨_,_,.one (.nil o G x s),by simp,h⟩
  | one h w u =>
    intro s
    exact ⟨_,_,.one (.one s h w),by simp,u⟩
  | @fork t o G x y a G' b z c d h left bridge w right u l r =>
    intro s
    obtain ⟨b₀,k₀,p₀,m₀,d₀⟩ := l (hand o t G :: s)
    obtain ⟨b₁,k₁,p₁,m₁,d₁⟩ := r s
    have p := (NR15.Run.Walk.one (Step.fork (f:=f) (g:=g) o G x s h)).trans p₀
    have q := (p.trans (.one (.bridge s bridge w))).trans p₁
    refine ⟨_,_,q,?_,by linarith⟩
    dsimp only at m₀ m₁ ⊢
    split at m₀ <;> split at m₁ <;> split <;> omega

end NR15.Flag.Aux.Cascade
