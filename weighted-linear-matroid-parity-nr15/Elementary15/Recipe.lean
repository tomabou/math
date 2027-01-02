import Elementary15.Code
import Elementary15.Sound
import NR53.InitLabReadCover

/-!
# Elementary rules for an individual suspended read

`Read g r q k x y t` derives the result and the cost of evaluating a recipe.
The lookup that triggers it costs a further `q`. Each newly suspended entry
comes with a derivation for every index and a bound covering that lookup too.
Only the chosen branch of a test needs a derivation.
-/
set_option autoImplicit false
namespace NR15.Elementary
open NR53

inductive Read {F R : Type} [Field F] [DecidableEq F] :
    {A B : Type} → ReadRecipe F R A B → Mem R → ℕ → ℕ → A → B → ℕ → Prop where
  | plain {X Y : Type} {p : Code F X Y} {r : Mem R} {q k t : ℕ} {x : X} {y : Y} :
      Exec p q x y t → Read (.plain p) r q k x y t
  | ref {X : Type} {p : Code F X ℕ} {r : Mem R} {q k t i : ℕ} {x : X} :
      1 ≤ q → Exec p q x i t → Read (.ref p) r q k x (r i) (t+q)
  | pair {X Y Z : Type} {g : ReadRecipe F R X Y} {h : ReadRecipe F R X Z}
      {r : Mem R} {q k t u : ℕ} {x : X} {y : Y} {z : Z} :
      Read g r q k x y t → Read h r q k x z u → Read (.pair g h) r q k x (y,z) (t+u)
  | prepare {X Y Z : Type} {p : Code F X Y} {g : ReadRecipe F R Y Z}
      {r : Mem R} {q k t u : ℕ} {x : X} {y : Y} {z : Z} :
      Exec p q x y t → Read g r q k y z u → Read (.prepare p g) r q k x z (t+u)
  | yes {X Y : Type} {p : Code F X Bool} {g h : ReadRecipe F R X Y}
      {r : Mem R} {q k t u : ℕ} {x : X} {y : Y} :
      Exec p q x true t → Read g r q k x y u → Read (.branch p g h) r q k x y (t+1+u)
  | no {X Y : Type} {p : Code F X Bool} {g h : ReadRecipe F R X Y}
      {r : Mem R} {q k t u : ℕ} {x : X} {y : Y} :
      Exec p q x false t → Read h r q k x y u → Read (.branch p g h) r q k x y (t+1+u)
  | store {X Y : Type} {g : ReadRecipe F R X (Mem Y)} {p : Code F X ℕ}
      {h : ReadRecipe F R X Y} {r : Mem R} {q k t u v i : ℕ} {x : X} {a : Mem Y} {y : Y} :
      Read g r q k x a t → Exec p q x i u → Read h r q k x y v →
      Read (.store g p h) r q k x (NR53.store a i y) (t+u+v+1)
  | array {X Y : Type} {g : ReadRecipe F R (X × ℕ) Y} {r : Mem R}
      {q k : ℕ} {x : X} {a : Mem Y} (u : ℕ → ℕ) :
      (∀ i, Read g r q k (x,i) (a i) (u i)) →
      (∀ i, q + u i ≤ k) → Read (.array g) r q k x a 1

variable {F R X Y : Type} [Field F] [DecidableEq F]

private theorem read_budgeted
    (g : ReadRecipe F R X Y) (r : Mem R) (q k : ℕ) (h : 1 ≤ q) (b : q ≤ k) (x : X)
    (a : g.Budgeted r q (k-q) x) :
    Read g r q k x (g.charged r q x).1 (g.charged r q x).2 := by
  induction g with
  | plain p => exact .plain (exec p q h x)
  | ref p => exact .ref h (exec p q h x)
  | pair _ _ j l => exact .pair (j _ a.1) (l _ a.2)
  | prepare p _ j => exact .prepare (exec p q h x) (j _ a)
  | branch p _ _ j l =>
    have test := exec p q h x
    rw [ReadRecipe.Budgeted] at a
    rw [ReadRecipe.charged]
    split
    next e =>
      rw [e] at test
      exact .yes test (j _ (by simpa [e] using a))
    next e =>
      have e' := Bool.eq_false_iff.mpr e
      rw [e'] at test
      exact .no test (l _ (by simpa [e'] using a))
  | store _ p _ j l => exact .store (j _ a.1) (exec p q h x) (l _ a.2)
  | array g j =>
    refine .array (fun i => (g.charged r q (x,i)).2) (fun i => j _ (a i).2) (fun i => ?_)
    exact (Nat.add_le_add_left (a i).1 q).trans (by omega)

/-- Convert a successful reserve check into a derivation at the exact cost. -/
theorem read (g : ReadRecipe F R X Y) (r : Mem R) (q k : ℕ) (h : 1 ≤ q) (x : X) (y : Y)
    (a : g.Covered r q k x y) : ∃ t, Read g r q k x y t ∧ q+t ≤ k := by
  obtain ⟨rfl,b,c⟩ := a
  exact ⟨_,read_budgeted g r q k h ((Nat.le_add_right _ _).trans b) x c,b⟩

variable {g : ReadRecipe F R X Y} {r : Mem R} {q k t : ℕ} {x : X} {y : Y}

/-- Conversely, the rules determine the value and cost and respect every nested bound. -/
theorem Read.correct (d : Read g r q k x y t) :
    g.charged r q x = (y,t) ∧ g.Budgeted r q (k-q) x := by
  induction d with
  | plain a => exact ⟨a.sound,trivial⟩
  | ref _ a => simp [ReadRecipe.charged,ReadRecipe.Budgeted,a.sound]
  | pair _ _ j l =>
    simp [ReadRecipe.charged,ReadRecipe.Budgeted,j.1,j.2,l.1,l.2]
  | prepare a _ j | yes a _ j | no a _ j =>
    simp [ReadRecipe.charged,ReadRecipe.Budgeted,a.sound,j.1,j.2]
  | store _ a _ j l =>
    simp [ReadRecipe.charged,ReadRecipe.Budgeted,a.sound,j.1,j.2,l.1,l.2]
  | array u _ b j =>
    constructor
    · rw [ReadRecipe.charged]
      exact congrArg (fun a => (a,1)) (funext (fun i => by rw [(j i).1]))
    · intro i
      refine ⟨?_,(j i).2⟩
      rw [(j i).1]
      exact Nat.le_sub_of_add_le' (b i)

theorem Read.sound (d : Read g r q k x y t) : g.charged r q x = (y,t) :=
  d.correct.1

theorem Read.covered (d : Read g r q k x y t) (b : q+t ≤ k) : g.Covered r q k x y := by
  unfold ReadRecipe.Covered
  rw [d.sound]
  exact ⟨rfl,b,d.correct.2⟩

theorem covered_iff_read (h : 1 ≤ q) :
    g.Covered r q k x y ↔ ∃ t, Read g r q k x y t ∧ q+t ≤ k :=
  ⟨read g r q k h x y,fun ⟨_,d,b⟩ => d.covered b⟩

theorem charged_one (g : ReadRecipe F R X Y) (r : Mem R) (x : X) :
    g.charged r 1 x = g.run r x := by
  induction g <;> simp_all only [ReadRecipe.charged,ReadRecipe.run,Scope.single]

theorem budgeted_one (g : ReadRecipe F R X Y) (r : Mem R) (b : ℕ) (x : X) :
    g.Budgeted r 1 b x ↔ g.Safe r b x := by
  induction g <;> simp_all only [ReadRecipe.Budgeted,ReadRecipe.Safe,Scope.single,charged_one]

/-- At unit price the derivation and slot bound exactly express the flow's
reserve check, including the cost at every index of every nested table. -/
theorem read_unit (g : ReadRecipe F R X Y) (r : Mem R) (b : ℕ) (x : X) (y : Y) :
    (∃ t, Read g r 1 (1+b) x y t ∧ 1+t ≤ 1+b) ↔ g.Fits r b x ∧ (g.run r x).1 = y := by
  rw [← covered_iff_read (le_refl 1)]
  simp only [ReadRecipe.Covered,ReadRecipe.Fits,charged_one,Nat.add_sub_cancel_left,
    Nat.add_le_add_iff_left,budgeted_one]
  exact and_comm

end NR15.Elementary
