import WLMI.Trials.OneCode

/-! # Composing a verified reduction with a Las Vegas solver -/
noncomputable section
namespace WLMI.Uniform
open LV Model Finset
variable {K : Type} [Field K] [DecidableEq K] {Ω : Type} {r n k m a b t d : ℕ}
  {f : Input K r n → Input K k m} {g : Output k m → Output r n}
  (A : Build K f a) (B : Build K g b) (p : Solver K k m Ω) (x : Input K r n)

def wrap : Solver K r n Ω :=
  ⟨p.coins,.seq (.pair (.seq (.atom .fst) A.program) (.atom .snd)) (.seq p.code B.program)⟩

def frame (c e : Twin.Tree) (s : Shape) : Shape :=
  (s.1,.seq (.pair (.seq (.atom .fst) c) (.atom .snd)) (.seq s.2 e))

theorem wrap_shape :
    Twin.code (wrap A B p) = frame (Twin.tree A.program) (Twin.tree B.program) (Twin.code p) := rfl

theorem wrap_run (w : Ω) :
    ((wrap A B p).run x w).1 = g (p.run (f x) w).1 ∧
    ((wrap A B p).run x w).2 ≤ (p.run (f x) w).2+(a+b+3) := by
  simp only [wrap,Program.run,Cmd.run,Atom.ticks,addCost,(A.spec x).1]
  have ht := (A.spec x).2
  obtain ⟨he,hb⟩ := B.spec (p.code.run (f x,w)).1
  exact ⟨he,by omega⟩

theorem wrap_mean [Fintype Ω] :
    (wrap A B p).expect x ≤ p.expect (f x)+((a+b+3 : ℕ):ℝ) := by
  have hn : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast (p.coins.card ▸
    (by positivity : 0 < 2^p.coins.bits) : 0 < Fintype.card Ω)
  unfold Program.expect
  calc
    _ ≤ (∑ w, (((p.run (f x) w).2:ℝ)+((a+b+3:ℕ):ℝ))) / (Fintype.card Ω:ℝ) := by
      apply div_le_div_of_nonneg_right _ hn.le
      apply sum_le_sum
      exact fun w _ => by exact_mod_cast (wrap_run A B p x w).2
    _ = _ := by
      rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,add_div,mul_div_cancel_left₀ _ hn.ne']

theorem wrap_ok (h : Checked p (f x) t d)
    (hg : ∀ y, Correct (f x) y → Correct x (g y)) :
    Checked (wrap A B p) x (t+(a+b+3)) (d+(a+b+3)) := by
  let _ := p.coins.space
  refine ⟨fun w => ?_,?_⟩
  · obtain ⟨y,z,he,hc,hz⟩ := h.1 w
    obtain ⟨h₁,h₂⟩ := wrap_run A B p x w
    rw [he] at h₁ h₂
    exact ⟨_,_,rfl,h₁.symm ▸ hg y hc,h₂.trans (Nat.add_le_add_right hz _)⟩
  · rw [Nat.cast_add]
    exact (wrap_mean A B p x).trans (add_le_add_left h.2 _)

end WLMI.Uniform
