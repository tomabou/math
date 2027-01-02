import NR15.Chain.Code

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


theorem pos (h₁ : Leaf x y c₀) : 1 ≤ c₀ := by
  obtain ⟨_,_,_,_,_,w₀⟩ := h₁.1
  exact w₀

theorem Result.leaf (h₁ : Leaf x y c₀) (g₀ : size x = 1) : Result δ x y c₀ :=
  Bisect.Tree.leaf (decide_eq_true g₀) (pos h₁) h₁

theorem Result.node (x' : Task F) (h₁ : Result δ (bottom x) y₁ c₁)
    (h₂ : Result δ x' y₂ c₂) (e : size x ≠ 1)
    (k₁ : size (bottom x) < size x) (k₂ : size x' < size x)
    (p₁ : Send δ (x,y₁) x' c₀) (p₂ : Join ((x,y₁),y₂) y c₀) :
    Result δ x y (c₀+(c₁+c₂)) := by
  refine Bisect.Tree.node (l:=⟨bottom x,y₁,size (bottom x),c₁⟩)
    (u:=⟨x',y₂,size x',c₂⟩) (w:=c₀)
    (decide_eq_false e) p₁.contacts.pos rfl h₁ h₂ k₁ k₂ le_rfl p₁ p₂

theorem pop (q : Good goal a₀ b₀) :
    (Repair.printed b₀.state).1 = (n,goal.rows) := by
  obtain ⟨_,k⟩ := q.holds
  exact k.width

theorem ready_slot (d₀ : Release r a₁ a₀ (book i) R)
    (q : Receipt goal r a₁ a₀ b₀ b₁ (book i) G m₀ L k)
    (y₀ : Good goal a₀ b₀)
    (s₀ : See goal.rows (Bank.area r) (hub b₀) (surface a₀ b₀) v)
    (t₀ : Window b₀.rows w R o 1) :
    Result δ (task p H book i 1 o b₀.state v w)
      (ans b₁.state m₀ (book i).2.1) k :=
  Result.leaf ⟨q.single d₀ y₀ s₀ t₀,rfl⟩ rfl


end NR15.Chain
