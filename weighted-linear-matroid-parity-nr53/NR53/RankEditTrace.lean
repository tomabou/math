import NR53.RankFileAddition
import NR53.RankFileInit

/-! A reference trace fixes both the evolving ordered file and the accumulated per-edit bounds. Script concatenation preserves both. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.OrderTree.Log
open Finset
variable {H n j a u k r c b : ℕ} {S U : Finset ℕ}
  {A B E K : Finset (Fin n)} {x y i : Fin n} {ρ τ : Fin n → ℕ} {σ : Fin n → Bool}
  {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}
variable {t t' : Book} {d₀ : Edit} {q : Anchor} {bit : Bool}
variable {T₀ : I → ℝ} {x₀ : I → X} {t₀ : X → Book} {q₀ : X → Anchor}
  {e₀ : X → Edit} {h₀ : X → ℕ}

def play (H : ℕ) (t : Book) : List Edit → Book × ℕ
  | [] => (t,0)
  | d::ds =>
    let y := play H (step H t d) ds
    (y.1,fee H t d+y.2)
def state (H : ℕ) (t : Book) (ds : List Edit) := (play H t ds).1
def spent (H : ℕ) (t : Book) (ds : List Edit) := (play H t ds).2

@[simp] theorem spent_nil (H : ℕ) (t : Book) : spent H t [] = 0 := rfl

theorem state_append (H : ℕ) (t : Book) (ds es : List Edit) :
    state H t (ds ++ es) = state H (state H t ds) es := by
  induction ds generalizing t with
  | nil => rfl
  | cons d ds ih => exact ih (step H t d)

theorem spent_append (H : ℕ) (t : Book) (ds es : List Edit) :
    spent H t (ds ++ es) = spent H t ds + spent H (state H t ds) es := by
  induction ds generalizing t with
  | nil => exact (zero_add _).symm
  | cons d ds ih =>
    change fee H t d + spent H (step H t d) (ds ++ es) =
      (fee H t d + spent H (step H t d) ds) + spent H (state H (step H t d) ds) es
    rw [ih,add_assoc]

structure Run (H : ℕ) (S : Finset ℕ) (t : Book) (ds : List Edit)
    (U : Finset ℕ) (t' : Book) : Prop where
  end_eq : state H t ds = t'
  time : spent H t ds + prepay H U ≤ ds.length*perInsert H + prepay H S

theorem Run.id (H : ℕ) (S : Finset ℕ) (t : Book) : Run H S t [] S t :=
  ⟨rfl,by simp⟩

theorem Run.thenRun {V : Finset ℕ} {t'' : Book} {ds es : List Edit}
    (d : Run H S t ds U t') (v : Run H U t' es V t'') : Run H S t (ds ++ es) V t'' := by
  refine ⟨by rw [state_append,d.end_eq,v.end_eq],?_⟩
  rw [spent_append,d.end_eq,List.length_append,add_mul]
  have a := d.time
  have b := v.time
  omega

/-! Drop all labels outside a retained set, at the cost of one indicator operation each. -/
theorem access_le (H : ℕ) : access H ≤ perInsert H := by
  unfold access perInsert
  nlinarith

theorem Shows.restrict_order (d : Shows H S t σ K ρ)
    (q : ∀ i ∈ K, ∀ j ∈ K, ρ i < ρ j ↔ τ i < τ j) :
    Shows H S t σ K τ :=
  ⟨d.count,d.view,d.valid,d.name,d.stop,
    fun i r j u => (d.order i r j u).trans (q i r j u)⟩

end NR53.OrderTree.Log
