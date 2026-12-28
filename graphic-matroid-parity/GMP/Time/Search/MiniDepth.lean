import GMP.Time.Search.MiniOrbit
import GMP.Time.Search.MiniTrace

/-!
# A uniform bound on local transition counts
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

open Classical in
noncomputable def leftSet (k : ℕ) (R : Rel) :=
  Finset.univ.filter (fun e : Fin k × Fin k => ¬R e.1 e.2)

noncomputable def remaining (k : ℕ) (R : Rel) := (leftSet k R).card

theorem remaining_le (k : ℕ) (R : Rel) : remaining k R ≤ k*k := by
  simpa only [remaining,Fintype.card_prod,Fintype.card_fin] using Finset.card_le_univ (leftSet k R)

theorem remaining_lt {k i j : ℕ} {R S : Rel} (h : ∀ x y, R x y → S x y)
    (a : i < k) (b : j < k) (r : ¬ R i j) (s : S i j) :
    remaining k S < remaining k R := by
  classical
  unfold remaining leftSet
  refine Finset.card_lt_card ⟨?_,?_⟩
  · intro e p
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun q => (Finset.mem_filter.mp p).2 (h _ _ q)⟩
  intro le
  let z : Fin k × Fin k := (⟨i,a⟩,⟨j,b⟩)
  have yes : z ∈ leftSet k R := by unfold leftSet; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,r⟩
  exact (Finset.mem_filter.mp (le yes)).2 s

theorem remaining_stamp {k i j : ℕ} {R : Rel} (a : i < k) (b : j < k) (r : ¬ R i j) :
    remaining k (stampR R i j) < remaining k R :=
  remaining_lt (fun _ _ p => .inl p) a b r (.inr ⟨rfl,rfl⟩)

theorem remaining_weld {k i j : ℕ} {R : Rel} (v : Equivalence R)
    (a : i < k) (b : j < k) (r : ¬ R i j) :
    remaining k (joinR R i j) < remaining k R :=
  remaining_lt (fun _ _ p => .inl p) a b r (.inr (.inl ⟨v.refl _,v.refl _⟩))

def pairBudget (t : Kit) : Run ℕ :=
  Cost.bind (Cost.mul t.1.1 t.1.1) fun w =>
  Cost.bind (Cost.add w w) fun d => Cost.add d 1

theorem pairBudget_expr : Expr Bit pairBudget := by certify_cost
theorem Kit.Valid.pairBudget {k : ℕ} {t : Kit} (v : Kit.Valid k t) :
    Mini.pairBudget t = (k*k+k*k+1,5) := by
  simp only [Mini.pairBudget,Cost.bind,Cost.mul,Cost.add,v.rows]

end GMP.Search.Mini

