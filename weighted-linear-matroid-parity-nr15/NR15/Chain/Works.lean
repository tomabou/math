import NR15.Chain.Pair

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


theorem Works.parent {j : ℕ} (q : Good goal a₀ b₀)
    (d₀ : k/2 = d) (m : k = d+l) (z₀ : 0 < d) (z₁ : 0 < l)
    (s₀ : Stage p goal.color goal.rows H N h J) (fit : d ≤ H)
    (a : Marked S (book i).1) (a' : Marked E (book (i+d)).1) (e : E ⊆ S)
    (q₁ : Effect goal.rows goal.color a₀ a₁ b₀ b₁ E m₁ L₁ G₁ t)
    (b : Covered δ p goal.color goal.rows t H N h J Q G₁
      (Handoff.request p n t H b₀.state b₁.state m₁) E)
    (l₁ : Works δ p H book (i+d) l (R+d) goal.rows E a₀ b₀ b₁ m₁ t c₁)
    (l₂ : Works δ p H book i d R goal.rows S a₁ b₁ b₂ m₂ j c₂) :
    Works δ p H book i k R goal.rows S a₀ b₀ b₂ (Journal.meet n m₁ m₂) (t+j)
      (fee δ N H Q p S E d+(c₁+c₂)) := by
  intro v w o u k₀
  let x := task p H book i k o b₀.state v w
  let y := output b₁ m₁ t
  have h₁ := load (p:=p) (H:=H) q a a' d₀ u k₀
  have z : report x y = Handoff.request p n t H b₀.state b₁.state m₁ := by
    rw [report,show axes x = n from h₁.size]
    rfl
  rw [← z] at b
  obtain ⟨f₀,s₁,r₀⟩ := transmission b s₀ q₁ e h₁ fit
  have r₁ : Result δ (next x y) (output b₂ m₂ j) c₂ := by
    have f₂ : next x y = task p H book i d 0 b₁.state (next x y).2.2.1 (next x y).2.2.2 := by
      unfold next
      rw [show split x = d from d₀]
      rfl
    rw [f₂]
    exact l₂ _ _ _ s₁ r₀
  have k₂ : Window b₀.rows w R o (d+l) := m ▸ k₀
  have r₂ := l₁ v w (o+d) (fun i x j y => u i (e x) j (e y)) k₂.more
  exact rule q d₀ m z₀ z₁ r₂ f₀ r₁


end NR15.Chain
