import NR53.RestartRange

/-! Count surviving rows by injection into the true bits of the previous tableau. No rank assumption on the original matrix is needed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) m}
  {a : Layout p S n} {e : Fin m ↪ Fin n} {V : Selection p}
  {i j k : Fin n} {x : Shrink F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l : Ordinary.Answer} {v : Addr}

variable {side₀ : Fin n → Bool} {γ : Spin.Structure (Fin m)}
  {y : Package F} {M : Form F (Fin m → F)} {A₂ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {P₂ : FamilyOut F (Fin m)} {c : Mem F} {root : Mem ℕ}
open Spin.Crop

variable {z : Request F} {f₀ : Ordinary.Name p S × Bool ↪ Fin n}

theorem row_bound (u : Holds A w L J S a d v l x.2.1) (b : Assign x.1 e (leafBits n x.2.1)) :
    x.rows ≤ d := by
  obtain ⟨C,s,_,t,g⟩ := u.form
  have r : Fintype.card {i // rowBits m x.rows i = true} = x.rows := by
    rw [← side_eq]
    exact Flip.first_count b.bound
  let f : {i // rowBits m x.rows i = true} → {j // s j = true} := fun i =>
    ⟨e i.val,(t.color _).symm.trans ((b.row _).mp (of_decide_eq_true i.property))⟩
  exact r.symm.le.trans ((Fintype.card_le_of_injective f
    (fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h)))).trans g.le)

def Rebuilt (A : Mat F r p) (w : Fin p → ℤ) (L : Prices r h) (J : Selection p)
    (S : Selection r) (l : Ordinary.Answer) (y : Package F) :=
  ∃ (m : ℕ) (τ : Reprice.Task (Ordinary.Name p S) m)
    (γ : Spin.Structure (Fin m)), ∃ q P₂ A₂ M, Supports A w L J S l τ y γ q P₂ A₂ M

set_option maxHeartbeats 900000 in
theorem Locates.rebuild (u : Locates z.1 a f₀)
    (lit : ∀ j, z.2.1.1.2.1 (a.unit j).val = true)
    (gray : ∃ b, ∀ j : ↥S, z.2.1.1.2.1 (f₀ (.inr j,true)).val = b)
    (b : Holds A w L J S a d v l z.2.1) (c : Archived a α q z.2.1 true z.2.2)
    (y : Twin a (shades n z.2.1)) :
    Rebuilt A w L J S l (clean (package (copy z))) ∧ (copy z).1.rows ≤ d ∧
    (copy z).1.width ≤ n ∧ (copy z).1.count = α.nodes := by
  obtain ⟨m,τ,e,t,g⟩ := u.place lit gray w J
  obtain ⟨γ,P₂,A₂,M,r,_⟩ := t.bridge g b c y
  refine ⟨⟨m,τ,γ,_,_,_,_,r.clean⟩,row_bound (x:=(copy z).1) b t.assigned,?_,c.length⟩
  exact (sort_bound z.1.includeAt z.2.1.1.2.1 z.1.size).trans u.size.le

end NR53.Branched.Restart
