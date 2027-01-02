import NR15.Ridge.Bump

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Ridge

open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide
variable {F : Type} [Field F] [DecidableEq F] {n k l m : ℕ}
  {U H Y : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {q : Fin n → Y}
  {z z' : Cabinet F} {f : Mem Bool} {i j : Fin n}
  {ι : Type*} {price : ι → ℝ}
open Matrix
variable {X : Type} {τ : Reprice.Task X n} {R T : ℕ} {v v' : Grid F}
  {r : Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {a b c : Deck F n} {d t o : ℕ} {u y : Fin n → F} {i₀ : Fin n}
  {p s : Fin n → ℤ} {L : Set (Fin n)} {h h' : Fin n → Pile F} {P₀ : FamilyOut F (Fin n)}
  {l₀ : List (Cabinet F)}
variable {δ μ : Fin n → ℕ}

def Still (a b : Deck F n) (i : Fin n) :=
  b.pin i = a.pin i ∧ (b.pole i).2 = (a.pole i).2
structure Raised (a b : Deck F n) (i : Fin n) : Prop where
  prev : Pile.Same (a.pole i) (Pile.pop (b.pole i))
  head : (Pile.top (b.pole i)).2.1 = (a.pin i).val
  pos : 0 < high b i

theorem Raised.equ (g : Raised a b i) :
    high b i = high a i + 1 ∧
    (∀ d, d ≤ high a i → tip b (d+1) i = tip a d i) ∧
    ∀ d, d < high a i → coeff b (d+1) i = coeff a d i := by
  refine ⟨?_,fun d l => head_step g.prev g.head l _ _,fun d l => ?_⟩
  · unfold high
    rw [g.prev.height];exact (Nat.sub_add_cancel g.pos).symm
  rw [coeff,coeff,cell_step g.prev l]

theorem Still.equ (g : Still a b i) :
    high b i = high a i ∧
    (∀ d, d ≤ high a i → tip b d i = tip a d i) ∧
    ∀ d, d < high a i → coeff b d i = coeff a d i := by
  refine ⟨congrArg Prod.fst g.2,?_,?_⟩
  · rintro (_|d) _
    · exact g.1
    simp only [tip,head,cell,g.2]
  intro d l
  simp only [coeff,cell,g.2]

open Classical
def add (g : Fin n → Prop) (i : Fin n) : ℕ := if g i then 1 else 0

theorem create (g : Fin n → Prop) (u : Aligned a)
    (v : ∀ i j, b.pin i = b.pin j → (g i ↔ g j)) (e : ∀ i, b.pin (a.pin i) = b.pin i)
    (hit : ∀ i, g i → Raised a b i) (off : ∀ i, ¬g i → Still a b i) :
    Bump a b (add g) := by
  refine ⟨u,fun i => by unfold add; split <;> decide,
    fun i j p => by simp only [add,v i j p],e,?_,?_,?_⟩
  · intro i
    by_cases h : g i
    · simpa only [add,h,↓reduceIte] using (hit _ h).equ.1
    simpa only [add,h,↓reduceIte,Nat.add_zero] using (off _ h).equ.1
  · intro i d l
    by_cases h : g i
    · simpa only [add,h,↓reduceIte] using (hit _ h).equ.2.1 d l
    simpa only [add,h,↓reduceIte,Nat.add_zero] using (off _ h).equ.2.1 d l
  intro i d l
  by_cases h : g i
  · simpa only [add,h,↓reduceIte] using (hit _ h).equ.2.2 d l
  simpa only [add,h,↓reduceIte,Nat.add_zero] using (off _ h).equ.2.2 d l


end NR15.Ridge
