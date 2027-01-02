import NR15.Chain.Frame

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


def Works (δ : ℝ) (p : Mouth.Scale) (H : ℕ) (book : Mem Page)
    (i k R b : ℕ) (S : Set (Fin n)) (a₀ : Old F n) (b₀ b₁ : New F n)
    (m₀ : Mem ℕ) (t : ℕ) (c₀ : ℝ) :=
  ∀ v w o, See b S (hub b₀) (surface a₀ b₀) v →
    Window b₀.rows w R o k →
      Result δ (task p H book i k o b₀.state v w) (output b₁ m₀ t) c₀

theorem load (q : Good goal a₀ b₀) (m₁ : Marked S (book i).1)
    (m₂ : Marked E (book (i+d)).1) (d₀ : k/2 = d)
    (e : See goal.rows S (hub b₀) (surface a₀ b₀) v) (u₀ : Window b₀.rows w R o k) :
    Loaded (task p H book i k o b₀.state v w) a₀ b₀ goal.rows R d S E := by
  refine ⟨congrArg Prod.fst (pop q),congrArg Prod.snd (pop q),d₀,e,
    u₀.less (by omega),?_⟩
  unfold added
  change Marked _ (diff (Repair.printed b₀.state).1.1 (book i).1 (book (i+k/2)).1)
  rw [pop q,d₀]
  exact difference m₁ m₂

theorem rule (q : Good goal a₀ b₀) (d₀ : k/2 = d) (m₀ : k = d+l)
    (z₀ : 0 < d) (z₁ : 0 < l)
    (p₁ : Result δ (task p H book (i+d) l (o+d) b₀.state v w) y₁ c₁)
    (p₂ : Prepared δ (task p H book i k o b₀.state v w) y₁ c₀)
    (p₃ : Result δ (next (task p H book i k o b₀.state v w) y₁) y₂ c₂) :
    Result δ (task p H book i k o b₀.state v w)
      (ans y₂.1.1 (Journal.meet n y₁.1.2 y₂.1.2) (y₁.2+y₂.2)) (c₀+(c₁+c₂)) := by
  let a := task p H book i k o b₀.state v w
  have h : bottom a = task p H book (i+d) l (o+d) b₀.state v w := by
    have s : split a = d := d₀
    rw [bottom,s,show size a = k from rfl,show k-d=l by omega]
    rfl
  have z : axes a = n := congrArg Prod.fst (pop q)
  have x : (axes a:ℝ) ≤ c₀ := p₂.contacts.wide
  refine Result.node (next a y₁) (y₁:=y₁) (y₂:=y₂) ?_ p₃ (by change k ≠ 1;omega)
    ?_ ?_ ⟨rfl,p₂.contacts,p₂.asks,p₂.num,p₂.box⟩ ⟨?_,x,p₂.contacts.pos⟩
  · rw [h];exact p₁
  · rw [h];change l < k;omega
  · change k/2 < k;omega
  change _ = merge a y₁ y₂
  rw [merge,z]


end NR15.Chain
