import GMP.Ownership.Live
import GMP.Constants.Syntax
import GMP.Execution.Domains

/-!
# Independent address spaces with a constant charge

The high-level model gives each array its own address space. This
supplement checks the optional pairing calculation of Model.md.
Reserve offset zero for the length. In a table of scalar width w,
row i uses offsets w*i+1 through w*(i+1), including both ends.
An append leaves every old cell address unchanged.
-/

namespace GMP.Execution.Ownership.Addresses

def address (a i : ℕ) := (a+i)*(a+i+1)/2+i

def offset (w i j : ℕ) := w*i+j+1

variable {a b w i j r s : ℕ}

private theorem before (h : a+i < b+j) : address a i < address b j := by
  have h₁ := Nat.mul_le_mul h (Nat.succ_le_succ h)
  have h₂ : (a+i+1)*(a+i+1+1) = (a+i)*(a+i+1)+2*(a+i+1) := by
    rw [Nat.mul_add (a+i+1) (a+i+1) 1, Nat.add_mul (a+i) 1 (a+i+1)]
    omega
  change (a+i+1)*(a+i+1+1) ≤ (b+j)*(b+j+1) at h₁
  rw [h₂] at h₁
  unfold address
  omega

theorem coordinates (h : address a i = address b j) : a = b ∧ i = j := by
  rcases lt_trichotomy (a+i) (b+j) with t|t|t
  · exact False.elim ((before t).ne h)
  · unfold address at h
    rw [t] at h
    omega
  exact False.elim ((before t).ne h.symm)

theorem length_separate : address a 0 ≠ address b (offset w i j) := by
  intro h
  have eq := (coordinates h).2
  unfold offset at eq
  omega

private theorem earlier (hj : j < w) (hi : i < r) : offset w i j < offset w r s := by
  have h : w*(i+1) ≤ w*r := Nat.mul_le_mul_left w hi
  rw [Nat.mul_succ] at h
  unfold offset
  omega

theorem unique_cell (hj : j < w) (hs : s < w)
    (h : address a (offset w i j) = address b (offset w r s)) :
    a = b ∧ i = r ∧ j = s := by
  obtain ⟨same,eq⟩ := coordinates h
  refine ⟨same,?_⟩
  rcases lt_trichotomy i r with lt|e|gt
  · exact False.elim ((earlier hj lt).ne eq)
  · subst r
    exact ⟨rfl,Nat.add_left_cancel (Nat.succ.inj eq)⟩
  exact False.elim ((earlier hs gt).ne eq.symm)

/-- A quadratic bound on every intermediate, including the product
before division. -/
theorem bounded (a i : ℕ) :
    let d := a+i
    ∀ z ∈ [d,d+1,d*(d+1),2,d*(d+1)/2,address a i], z ≤ (d+2)*(d+2) := by
  have eq : (a+i+2)*(a+i+2) = (a+i)*(a+i+1)+3*(a+i)+4 := by
    rw [Nat.add_mul (a+i) 2 (a+i+2), Nat.mul_add (a+i) (a+i) 2,
      Nat.mul_add (a+i) (a+i) 1]
    omega
  simp only [List.mem_cons,List.not_mem_nil,or_false,address]
  intro z hz
  rw [eq]
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

def pairCode (F : Type) : ScalarTerm F (ℕ × ℕ) ℕ :=
  .bind (.idx .add (.fst .arg) (.snd .arg)) <|
  .bind (.idx .add (.snd .arg) (.lit .index 1)) <|
  .bind (.idx .mul (.snd (.fst .arg)) (.snd .arg)) <|
  .bind (.idx .add (.lit .index 1) (.lit .index 1)) <|
  .bind (.idx .div (.snd (.fst .arg)) (.snd .arg)) <|
  .idx .add (.snd .arg) (.snd (.fst (.fst (.fst (.fst (.fst .arg))))))

def cell (F : Type) : Code F (ℕ × ℕ × ℕ × ℕ) ℕ :=
  .observe <|
  .bind (.idx .mul (.fst (.snd .arg)) (.fst (.snd (.snd .arg)))) <|
  .bind (.idx .add (.snd .arg) (.snd (.snd (.snd (.fst .arg))))) <|
  .bind (.idx .add (.snd .arg) (.lit .index 1)) <|
  .input (.pair (.fst (.fst (.fst (.fst .arg)))) (.snd .arg)) (pairCode F)

variable (F : Type)

theorem layout : Typed (cell F)
    (.pair .index (.pair .index (.pair .index .index))) .index := by
  with_unfolding_all repeat' constructor

theorem literals : Constants.literals (cell F) = [] := by
  simp [Constants.literals,cell,pairCode,Constants.term,Constants.view,Constants.fields]

def operations (k : ℕ) : List Event :=
  (List.replicate k [.arithmetic,.assign]).flatten ++ [.arithmetic]

variable [Field F] [DecidableEq F]

theorem pair_eval (a i : ℕ) :
    (pairCode F).eval (a,i) = (address a i,operations 5) := by
  simp only [pairCode,ScalarTerm.eval,ReadView.run,Index.run,join,op]
  rfl

theorem cell_eval (a w i j : ℕ) :
    let z := (address a (offset w i j),operations 8)
    (cell F).Defined (a,w,i,j) ∧ (cell F).Executes (a,w,i,j) z ∧ z.2.length = 17 := by
  refine ⟨?_,((cell F).executes_iff _ _).mpr ?_,rfl⟩
  · simp [cell,Code.Defined,ScalarTerm.Defined,pairCode,Index.allowed,ScalarTerm.eval,
      ReadView.run,Index.run,op]
  simp only [cell,Code.eval,ScalarTerm.eval,ReadView.run,Index.run,join,op,pair_eval]
  rfl

end GMP.Execution.Ownership.Addresses

