import NR15.Chain.Process

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chain

open NR53 Front Wedge Phys Repair NR15.Bank NR15.Ridge NR15.Handoff
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n b H N h J i k l m o t d R Q : ℕ}
 {a a₀ a₁ a₂ : Old F n} {b₀ b₁ b₂ : New F n} {z z' : Cabinet F}
 {p : Mouth.Scale} {S E U : Set (Fin n)} {χ : Fin n → Bool}
 {f : Mem Bool} {v w A V : Grid F} {m₀ m₁ m₂ : Mem ℕ}
 {G G₁ G₂ : Matrix (Fin n) (Fin n) F}
 {X : Type} {goal : Actual.Middle.Target F X n} {r : Actual.Middle.Layer F n}
 {ι : Type*} {T : ι → ℝ} {δ c₀ c₁ c₂ : ℝ} {book : Mem Page}
 {L L₁ L₂ L₃ : List (Stroke F n)}
 {κ : Spin.Archive F (Fin n)} {X₀ : List (Fin n)} {c : Deck F n} {σ : Fin n → ℤ}
variable {x : Task F} {y y₁ y₂ : Answer F} {s : Call F} {W : ℕ → Fin n → F}

variable {j u d₁ d₂ t₁ t₂ k₁ k₂ : ℕ} {E₁ E₂ S₁ S₂ : Set (Fin n)}


theorem Path.run (path₀ : Path goal.color book i k R a₁ a₀ S E t) (q₀ : Good goal a₀ b₀) :
    ∃ b₁ m₀ L G j, Process goal book i k R a₁ a₀ S E t b₀ b₁ m₀ L G j := by
  induction k using Nat.strong_induction_on generalizing i R a₁ a₀ S E t b₀ with
  | h k ih =>
    have l := path₀.pos
    by_cases y : k = 1
    · subst k
      cases path₀ with
      | cons _ v => have := v.pos; omega
      | single e =>
        obtain ⟨r,w₀,q,rfl⟩ := e.actual
        rw [e.time]
        obtain ⟨_,_,_,_,_,k⟩ := w₀.run q₀ q
        exact ⟨_,_,_,_,_,.single w₀ q₀ q e.live k⟩
    obtain ⟨_,_,_,_,_,rfl,p₀,p₁,e⟩ :=
      path₀.divide (d:=k/2) (l:=k-k/2) (by omega) (by omega) (by omega)
    obtain ⟨_,_,_,_,_,p⟩ := ih _ (show k-k/2 < k by omega) p₁ q₀
    obtain ⟨_,_,_,_,_,q⟩ := ih _ (show k/2 < k by omega) p₀ p.finish
    exact ⟨_,_,_,_,_,.pair rfl (by omega) e p q⟩

theorem Process.prior (q : Process goal book i k R a₁ a₀ S E t b₀ b₁ m₀ L G j)
    (e : Volume.End κ (deck n b₁.state) c L₃ goal.color (leafPrice n b₁.state) σ) :
    Volume.End κ (deck n b₀.state) c (L++L₃) goal.color (leafPrice n b₀.state) σ :=
  ⟨q.effect.story.axis.chain e.course,e.final,e.table⟩

end NR15.Chain
