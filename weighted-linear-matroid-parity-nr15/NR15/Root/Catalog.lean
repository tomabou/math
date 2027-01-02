import NR15.Root.Survey

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Index
open NR53 NR15.DP NR15.Run Finset Flag.Symbol

variable {F : Type} [Field F] [DecidableEq F] {M N X Y D S T V : Finset ℕ}
  {i j k l n p q h : ℕ} {u v w : ℕ → ℕ} {a b d : Clan}

variable {g : Door} {W : Window}

abbrev Book := Mem Page
abbrev Sites := ℕ → Finset ℕ
structure Catalog (M : Finset ℕ) (A : Sites) (h : ℕ) (v : ℕ → ℕ) (b : Book) (c : ℕ) : Prop where
  caps : ∃ f : ℕ → ℕ, (∀ i ∈ M, Survey (A i) h v (b i) (f i)) ∧ c = ∑ i ∈ M, f i

variable {A B : Sites} {book : Book} {c : ℕ} {x : Page}

theorem Catalog.empty (A : Sites) (h : ℕ) (v : ℕ → ℕ) (b : Book) :
    Catalog ∅ A h v b 0 := ⟨fun _ => 0,by simp⟩

variable (q₀ : Catalog M A h v book c)
include q₀

theorem Catalog.extend (f : ∀ i ∈ M, Coarsens (A i) v w) : Catalog M A h w book c := by
  obtain ⟨y,t,e⟩ := q₀.caps
  exact ⟨y,fun i r => (t _ r).extend (f _ r),e⟩

theorem Catalog.congr (f : ∀ i ∈ M, A i = B i) : Catalog M B h v book c := by
  obtain ⟨y,t,e⟩ := q₀.caps
  exact ⟨y,fun i r => f _ r ▸ t _ r,e⟩

theorem Catalog.add (m : i ∉ M) (s : Survey S h v x k) :
    Catalog (insert i M) (store A i S) h v (store book i x) (c+k) := by
  obtain ⟨y,t,e⟩ := q₀.caps
  refine ⟨store y i k,?_,?_⟩
  · intro j l
    rcases mem_insert.mp l with rfl|u
    · simp [s]
    have n : j ≠ i := fun e => m (e ▸ u)
    simpa [store,n] using t _ u
  rw [e,sum_insert m,add_comm]
  simp only [store,ite_true]
  congr 1
  apply sum_congr rfl
  intro a d
  symm; exact ite_eq_right (show a ≠ i from fun e => m (e ▸ d))

theorem Catalog.locate (u : i ∈ M) (G : Shows (A i) h g v) (p n : ℕ) :
    ∃ y j t r, (Index.locate F).Runs (h,g,book i,p,n) (y,j) t ∧
      Catalog M A h v (store book i y) r ∧ Last ((A i).filter fun l => v l ≠ p) n j ∧
      t + (h+1)*r ≤ (h+1)*(c+2) := by
  obtain ⟨f,q,rfl⟩ := q₀.caps
  obtain ⟨y,j,t,r,e,m,l,a⟩ := (q _ u).locate (F:=F) G p n
  refine ⟨y,j,t,∑ j ∈ M, store f i r j, e,?_,l,?_⟩
  · refine ⟨store f i r,?_,rfl⟩
    intro k s
    by_cases h : k = i
    · subst k; simpa
    simpa [store,h] using q _ s
  rw [← add_sum_erase _ _ u,← add_sum_erase M f u]
  have o : ∑ k ∈ M.erase i, store f i r k = ∑ k ∈ M.erase i, f k :=
    sum_congr rfl fun _ h => ite_eq_right (mem_erase.mp h).1
  rw [o]; simp only [store,ite_true]
  nlinarith

end NR15.Root.Index
