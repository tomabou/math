import NR15.WP.Scan

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


variable {z : Vector F}

open scoped Classical
def pick (s : ℕ → ℕ) (a : Col F) (n i : ℕ) :=
  if ∃ j < n, s j = i then a i else 0

theorem picked (s : ℕ → ℕ) (a : Col F) (n : ℕ) :
    Data (collect s (fun i => a (s i)) n) (pick s a n) := by
  induction n with
  | zero =>
    have : pick s a 0 = 0 := by ext; simp [pick]
    rw [this]; exact start
  | succ n ih =>
    have h : pick s a (n+1) = store (pick s a n) (s n) (a (s n)) := by
      funext i
      by_cases e : i = s n
      · subst i; rw [store_same,pick,ite_eq_left (show ∃ j < n+1, s j = s n from ⟨n,by omega,rfl⟩)]
      rw [store_other _ _ e]
      unfold pick
      have t : (∃ j < n+1, s j = i) ↔ ∃ j < n, s j = i := by
        exact ⟨fun ⟨j,j₀,v⟩ => ⟨j,lt_of_le_of_ne (Nat.le_of_lt_succ j₀)
          (fun t => e (v.symm.trans (congrArg s t))),v⟩,
          fun ⟨j,j₀,v⟩ => ⟨j,Nat.lt_succ_of_lt j₀,v⟩⟩
      simp only [t]
    rw [h,collect]
    by_cases p : a (s n) = 0
    · have eq : store (pick s a n) (s n) (a (s n)) = pick s a n := by
        funext i
        by_cases e : i = s n
        · subst i; simp [pick,p]
        exact store_other _ _ e
      rw [eq,add,ite_eq_left p]
      exact ih
    exact ih.put p _

def Lists (s : ℕ → ℕ) (n : ℕ) (a : Col F) :=
  ∀ i, a i ≠ 0 → ∃ j < n, s j = i

theorem fill (h : Lists s n a) (e : ∀ j < n, b j = a (s j)) :
    Data (collect s b n) a := by
  have v : pick s a n = a := by
    funext i
    unfold pick
    split
    · rfl
    next t => exact (by_contra fun v => t (h i (Ne.symm v)))
  have w : collect s b n = collect s (fun i => a (s i)) n := by
    clear h v
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [collect,collect,ih (fun j hj => e j (by omega)),e _ (by omega)]
  rw [w]
  have r := picked s a n
  rwa [v] at r

def On (R : Finset ℕ) (a : Col F) := ∀ i, a i ≠ 0 → i ∈ R

theorem Data.nonempty (g : Data z a) (v : On R a) :
    Present R a ↔ hi z ≠ 0 := by
  rcases g.high with ⟨e,u⟩|⟨q,w⟩
  · simp [Present,e,u]
  exact iff_of_true ⟨_,v _ w,w⟩ (by omega)

theorem Data.peak (g : Data z a) (v : On R a) (u : Present R a) :
    Peak R a (hi z-1) := by
  have e := (g.nonempty v).mp u
  have w := (g.high.resolve_left (fun z => e z.1)).2
  exact ⟨v _ w,w,fun i _ lt => by_contra fun p => lt.not_ge (by have := g.large i p;omega)⟩

theorem Data.initial (g : Data z a) (v : On R a) :
    (∃ i ∈ R, i < n ∧ a i ≠ 0) ↔ 0 < lo z ∧ lo z ≤ n := by
  rcases g.low with ⟨e,t⟩|⟨e,t⟩
  · simp [e,t]
  exact ⟨fun ⟨_,_,h,q⟩ => ⟨e,(g.small _ q).trans h⟩,
    fun ⟨_,le⟩ => ⟨_,v _ t,by omega,t⟩⟩

end NR15.WP
