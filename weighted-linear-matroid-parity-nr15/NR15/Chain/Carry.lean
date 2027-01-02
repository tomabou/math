import NR15.Chain.Pay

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

variable {Z : Grid F × Grid F}

def Filled (b H : ℕ) (a₀ : Old F n) (b₀ : New F n) (u : Desk F) :=
  u.1 = b₀.state ∧ Twin b n (surface a₀ b₀) u.2.1 ∧ Mouth.Lists u.2.2 n H b₀.rows

variable {D : Desk F}

theorem Filled.prepare (q : Filled b H a₀ b₀ D) (v : R+k ≤ H) (S : Set (Fin n)) :
    See b S (hub b₀) (surface a₀ b₀) D.2.1.1 ∧ Window b₀.rows D.2.2 R R k :=
  ⟨fun i _ j _ t _ => q.2.1.fst i j t j.isLt,
    fun j e i => q.2.2 i i.isLt _ (by omega)⟩

theorem Filled.result (q : Filled goal.rows H a₀ b₀ D)
    (e : Works δ p H book i k R goal.rows S a₀ b₀ b₁ m₀ t c₀)
    (v : R+k ≤ H) :
    Result δ (startAt (strip p H book i k R,D)) (output b₁ m₀ t) c₀ := by
  obtain ⟨u,w⟩ := q.prepare v S
  unfold startAt
  dsimp only
  rw [q.1]
  exact e _ _ _ u w

theorem Filled.update (q : Filled goal.rows H a₀ b₀ D) (p₀ : Good goal a₀ b₀)
    (e : Effect goal.rows goal.color a₀ a₁ b₀ b₁ S m₀ L G t)
    (m₁ : Marked S (book i).1) (s₀ : Stage p goal.color goal.rows H N h J)
    (g₀ : Covered δ p goal.color goal.rows t H N h J Q G
      (request p n t H b₀.state b₁.state m₀) S) (k R : ℕ) :
    let u := (strip p H book i k R,D)
    let y := output b₁ m₀ t
    Filled goal.rows H a₁ b₁ (after u y) ∧
      Done δ (args u y) (allFee δ N H Q p S) ∧
      Journal.PaidAt δ (ask (report (startAt u) y) (axes (startAt u)) H D.2.2)
        (bid δ N H (Q+(H+Mouth.mass p S))) := by
  intro u y
  have x : axes (startAt u) = n := by
    change (Repair.printed D.1).1.1 = n
    rw [q.1,pop p₀]
  have j : dark (startAt u) = goal.rows := by
    change (Repair.printed D.1).1.2 = goal.rows
    rw [q.1,pop p₀]
  have a : report (startAt u) y = request p n t H b₀.state b₁.state m₀ := by
    rw [report,x,← q.1]
    rfl
  obtain ⟨a₁,a₂⟩ := both g₀ m₁ e.stays q.2.1
  obtain ⟨l₁,l₂⟩ := g₀.actions _ _ (s₀.slots g₀.fits (d:=H) le_rfl) _ _ q.2.2
  refine ⟨⟨rfl,?_,?_⟩,?_,?_⟩
  · rw [e.table,after,args]
    dsimp only
    rw [a,j]
    exact a₁
  · rw [e.costs,after]
    dsimp only
    rw [a,x]
    exact l₁
  · rw [args,a,j]
    exact a₂
  rw [a,x]
  exact l₂.mono (bid_mono g₀.log s₀.height (Nat.add_le_add_left (min_le_right ..) _))

end NR15.Chain
