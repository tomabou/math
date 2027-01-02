import NR53.WideLabReleaseRoute
import NR53.ResetValid
import NR53.StackRunSource
import NR53.OrientKeep

/-! Keeping the metadata fixes every pivot priority independently of the contact grids. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Restore
open Branched Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) m}
  {a : Layout p S n} {e : Fin m ↪ Fin n} {V : Selection p}
  {i j k : Fin n} {x : Branched.Shrink F}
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
open Ledger.Masks
variable {σ : Script} {u u₀ : Grid F} {grades : ℕ → ℤ}
open Branched.Rescan.Period.Bound
variable {cap age : ℕ} {η : Spin.Structure (Fin m)} {j₀ : Fin m}
  {lit₀ : Fin m → Bool}
open Postorder.Split Contacts.Remap
variable {U : Copy F} {D : Table} {addr : Mem ℕ}
  {z₀ : Request F} {f₀ : Ordinary.Name p S × Bool ↪ Fin n}
  {ι : Type*} {δ : ℝ} {cost : ι → ℝ}

section
open Branched.Restitch
variable {R : Mem (Grid F)}

theorem change_favor (i : Fin n) (o : ℕ) :
    favored (withBlocks y R).1 n i o ↔ favored y.1 n i o := by
  induction o with
  | zero => rfl
  | succ o ih =>
    rw [favored,favored]
    by_cases e : Selected y.1 n o i
    · rw [ite_eq_left (show Selected (withBlocks y R).1 n o i from e),ite_eq_left e]
      rfl
    rw [ite_eq_right (show ¬Selected (withBlocks y R).1 n o i from e),ite_eq_right e]
    exact ih

theorem change_extent (i : Fin n) (o : ℕ) :
    Restitch.extent (withBlocks y R).1 n i o = Restitch.extent y.1 n i o := by
  induction o with
  | zero => rfl
  | succ o ih =>
    rw [Restitch.extent,Restitch.extent]
    by_cases e : Selected y.1 n o i
    · rw [ite_eq_left (show Selected (withBlocks y R).1 n o i from e),ite_eq_left e]
      rfl
    rw [ite_eq_right (show ¬Selected (withBlocks y R).1 n o i from e),ite_eq_right e]
    exact ih

theorem change_price (i : Fin n) (o : ℕ) :
    (withBlocks y R).1.price n o i = y.1.price n o i := by
  induction o with
  | zero => rfl
  | succ o ih =>
    unfold Refill.File.price at ih ⊢
    change ((withBlocks y R).1.write i.val o ((withBlocks y R).1.cell i.val o)).2.1 =
      (y.1.write i.val o (y.1.cell i.val o)).2.1
    have s : (withBlocks y R).1.flags = y.1.flags := rfl
    simp only [Refill.File.write,s]
    split <;> simp only [ih]

theorem change_priority (v : Priority y.1 n) :
    Priority (withBlocks y R).1 n := by
  intro o t j b i h₀ u d₀ nz z
  rw [change_favor] at u ⊢
  rw [change_price,change_price] at d₀
  rw [change_extent,change_extent] at z
  exact v o t j b i h₀ u d₀ nz z

end

/-! Use the run-wise product directly as the released file, before masking the dummy entries. -/
theorem patch {τ : Reprice.Task (Ordinary.Name p S) n}
    (u : AlignedFile A w L J S l τ y α q P₀ A₀ H)
    (R : Mem (Grid F)) (e : ∀ (i : Fin n), i.val < y.1.rows → ∀ (j : Fin n) o,
      R o i.val j.val = y.1.blocks o i.val j.val) :
    AlignedFile A w L J S l τ (withBlocks y R) α q P₀ A₀ H := by
  have transfer (o : ℕ) (V : Set (Fin n)) (B : Form F (Fin n → F))
      (r : StoredAt n y.1.rows y.1.blocks o V B) : StoredAt n y.1.rows R o V B := by
    intro i a b j d
    rw [e i b j]
    exact r _ a b _ d
  refine ⟨u.small,u.area,u.label,?_,u.pairs,u.count,
    transfer _ _ _ u.next,u.outside,u.legal,u.blank,u.light,
    u.listed,u.marks,u.mask,u.board,u.uniform,u.twin,u.basis,u.fees,u.signed⟩
  exact u.order.map (fun _ _ _ _ _ => transfer _ _ _)

theorem patch_base (z : Finalized A w L J V S l (package U) cap age)
    (b : Divided U.1 D) : Runs.Valid U.1.order D := by
  obtain ⟨m,τ,γ,q,P₂,A₂,M,t,p,d⟩ := z
  exact t.clean.admissible (U:=U) b

theorem patch_same (z : Finalized A w L J V S l (package U) cap age)
    (R : Mem (Grid F)) (b : ∀ i < U.1.rows, ∀ j < U.1.width, ∀ o,
      R o i j = U.1.order.result o i j) :
    Finalized A w L J V S l (withBlocks (package U) R) cap age := by
  obtain ⟨m,τ,γ,q,P₂,A₂,M,t,p,d⟩ := z
  have e : U.1.width = m := t.board.size
  exact ⟨m,τ,γ,q,P₂,A₂,M,patch t R
    (fun _ a j o => b _ a _ (j.isLt.trans_eq e.symm) o),change_priority p,d⟩

theorem patch_set (U : Copy F) (D : Table) :
    packRuns U D = withBlocks (package U) (Runs.build U.1.order D) := rfl

theorem patched (z : Finalized A w L J V S l (package U) cap age)
    (b : Divided U.1 D) :
    Runs.Valid U.1.order D ∧
      Finalized A w L J V S l (packRuns U D) cap age := by
  have h := patch_base z b
  rw [patch_set]
  exact ⟨h,patch_same z _ (fun _ a _ c o => h.correct a c o)⟩

theorem spans_good (q : Runs.Short.Sound U.1 D addr) :
    Fast.Good (packRuns U D).1 (Fast.spans U.1 D addr) := by
  have h := Fast.source (y:=U) q
  exact ⟨h.partition,h.inside,h.live,h.hit⟩

/-! Follow the sorted real-leg labels through the row permutation and the directory. -/
theorem oriented (b : Locates z₀.1 a f₀)
    (h : ∀ i, shades n z₀.2.1 (a.leg (i,false)) = 1 ↔ i ∈ J) :
    Restart.Oriented J (packRuns (copy z₀) D).2.1 (packRuns (copy z₀) D).1.table := by
  have v : Restart.Oriented J z₀.1.loc z₀.2.1 := by
    intro i
    rw [← h i,b.loc.tip]
    simp [shades,Branched.signs]
  exact b.side v

theorem reserved (b : Locates z₀.1 a f₀) (w : z₀.2.2.2.1.1 = n) :
    Reserved (copy z₀).1 := by
  obtain ⟨f,u,_⟩ := b.inside z₀.2.1.1.2.1
  intro i v
  let j : Fin (z₀.1.width z₀.2.1.1.2.1) := ⟨i,v⟩
  let X := (copy z₀).1
  have l : X.label i = (f j).val := u.label j
  change X.label i < z₀.2.2.2.1.1 ∧ X.pos (X.label i) = i
  rw [l,w]
  exact ⟨(f j).isLt,u.pos j⟩

end NR53.Wedge.Spin.Deferred.Ledger.Restore
