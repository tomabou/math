import NR15.Root.Parents

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Index
open NR53 NR15.DP NR15.Run Finset Flag.Symbol

variable {F : Type} [Field F] [DecidableEq F] {M N X Y D S T V : Finset ℕ}
  {i j k l n p q h : ℕ} {u v w : ℕ → ℕ} {a b d : Clan}

variable {g : Door} {W : Window}

variable  {book : Book} {c : ℕ} {x : Page}

variable {s : Sector F}

variable {α β γ : World} {Z Z' : Finset ℕ} {r : Bag}  {f : Vault}

variable {σ : Schema} {y y₁ y₂ : Device F} {a₀ b₀ : Col F} {ρ : F} {δ : Bool}

variable {A : Columns F} {links : Mem ℕ} {mark : DNS.Book} {P Q : Finset ℕ}

inductive Back (X : Finset ℕ) (A : Columns F) (p : ℕ) : Col F → Finset ℕ → Prop where
  | done {a : Col F} (z : ∀ j ∈ X, p ≤ j → a j = 0) : Back X A p a ∅
  | push {a : Col F} {j : ℕ} {P : Finset ℕ} (s : Peak X a j) (z : p ≤ j)
      (r : Back X A p (A j) P) : Back X A p a (insert j P)

theorem Back.replay (q : Back X A p (A i) P) : Replay X A p i P := by
  generalize e : A i = b at q
  induction q generalizing i with
  | done z => subst_vars; exact .endAt z
  | push s m _ ih => exact .more (e.symm ▸ s) m (ih rfl)

theorem Back.chain (q : Back X A 0 a₀ P) : Chain X A a₀ P := by
  induction q with
  | done z => exact .done (fun _ m => z _ m (Nat.zero_le _))
  | push s _ _ ih => exact .step s.1 s.2.1 s.2.2 ih

def follow (F : Type) [Field F] [DecidableEq F] :=
  ((hop F).loop traveling (by circuit)).seq
    (Job.step (fun t => t.2.2) (by circuit))

variable (g₀ : Grades X σ A v) (g₁ : Parents X σ A links) (o : 0 ∉ X)
include g₀ g₁ o

theorem Grades.path (p : ℕ) (m : DNS.Book.Good mark S) (a : Parent X a₀ i)
    (b : ∀ j ∈ X, a₀ j ≠ 0 → j < width σ ∧ v j < n) :
    ∃ P j x k, Back X A p a₀ P ∧ DNS.Book.Good x (P ∪ S) ∧
      Job.Path (hop F) traveling (route links p i mark) (route links p j x) k k ∧
      traveling (route links p j x) = false ∧ k ≤ n := by
  induction n using Nat.strong_induction_on generalizing i a₀ mark S with
  | h n ih =>
    by_cases d : i ≠ 0 ∧ p ≤ i
    · obtain ⟨m₁,p₁⟩ := a.1 d.1
      obtain ⟨l,q⟩ := b _ m₁ p₁
      have u := g₁ _ m₁ l
      have z : ∀ j ∈ X, A i j ≠ 0 → j < width σ ∧ v j < v i := by
        intro j w c
        obtain ⟨t,e⟩ := g₀.dag _ m₁ l _ w c
        exact ⟨t.trans l,e⟩
      obtain ⟨P,j,x,k,t,w,f',o',e⟩ := ih _ q (put_ok m i) u z
      refine ⟨insert i P,j,x,k+1,.push ⟨m₁,p₁,a.2⟩ d.2 t,?_,?_,o',by omega⟩
      · simpa [insert_union,union_insert] using w
      have e' : (hop F).Runs (route links p i mark) (route links p (links i) (put mark i)) 1 :=
        ⟨rfl,by decide⟩
      have u' : traveling (route links p i mark) = true := by simp [traveling,route,d.1,d.2]
      simpa only [add_comm (1:ℕ)] using Job.Path.more u' e' f'
    refine ⟨∅,i,mark,0,.done ?_,by simpa only [empty_union] using m,.nil _,?_,Nat.zero_le _⟩
    · intro j r s
      apply a.2 _ r
      by_cases m : i = 0
      · rw [m]; exact Nat.pos_of_ne_zero (fun e => o (e ▸ r))
      exact (lt_of_not_ge fun x => d ⟨m,x⟩).trans_le s
    apply Bool.eq_false_iff.mpr
    intro y; obtain ⟨r,s⟩ := Bool.and_eq_true_iff.mp y
    exact d ⟨of_decide_eq_true r,of_decide_eq_true s⟩

theorem Grades.follow (p : ℕ) (m : DNS.Book.Good mark S)
    (a : Parent X a₀ i) (s : Short X a₀ σ) :
    ∃ P x, Back X A p a₀ P ∧ DNS.Book.Good x (P ∪ S) ∧
      (Index.follow F).Runs (route links p i mark,2*count σ+1) x (rate h σ) := by
  obtain ⟨P,j,x,k,b,q,d,e,f'⟩ := g₀.path g₁ o p m a
    (fun j u v => ⟨s _ u v,g₀.cap _ u (s _ u v)⟩)
  exact ⟨P,x,b,q,_,⟨e,_,_,d,f',by unfold rate; nlinarith⟩,⟨rfl,rate_pos ..⟩⟩

end NR15.Root.Index
