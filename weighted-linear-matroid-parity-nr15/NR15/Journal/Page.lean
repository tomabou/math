import NR15.Journal.Story

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Journal

open NR53 NR53.Wedge NR53.Wedge.Spin NR15.Ridge NR15.Crown NR15.Tower Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l m d t w r e o u : ℕ}
  {i j x : Fin n} {a b c : Deck F n} {π ρ σ : Fin n → ℤ} {χ : Fin n → Bool}
  {f : ℕ → ℕ} {κ : Archive F (Fin n)} {L L₁ L₂ : List (Stroke F n)} {X : List (Fin n)}
  {α : Spin.Structure (Fin n)} {p : Mouth.Scale} {g : Fin n → ℕ}

variable {v : ℕ → ℕ} {y : Deck F n} {L₃ : List (Stroke F n)}


open NR15.Mouth NR15.Avenue
variable {P : Ridge.Layer n → Prop} {E : Finset ℕ} {r₀ : Stroke F n} {N R H D h : ℕ}
variable {K V J U : ℕ} {δ : ℝ}

variable {G : Matrix (Fin n) (Fin n) F} {z₀ z₁ : Glass F} {price : Mem ℤ}
  {A : Grid F} {Y : ℕ → Fin n → F}

open NR53.Front NR53.Phys NR15.Volume
variable {z z' z'' : Cabinet F} {m₀ m₁ m₂ : Mem ℕ}
 {ι : Type*} {T : ι → ℝ} {G₁ G₂ : Matrix (Fin n) (Fin n) F}

open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
variable {r₀₀ : Middle.Layer F n} {f₀ : Mem Bool} {v₀ v₁ : Grid F}
  {U₀ : Type} {τ : Reprice.Task U₀ n} {Q₀ : Fin n → Fin n}
  {M₀ M₁ : (Fin n → F) →ₗ[F] (Fin n → F)} {K₀ : Matrix (Fin n) (Fin n) F}
  {l₀ : List (Cabinet F)}


theorem recorded_size {Y : Type} {q : Fin n → Y} (e : Relates q f₀ l₀ L) :
    L.length = l₀.length := by
  induction e with
  | nil => rfl
  | cons _ _ _ ih => exact congrArg Nat.succ ih

theorem page (q : Settled r₀₀ τ z z' v₁ K₀ G M₀ M₁)
    (p₀ : Listed r₀₀.child (Recording.label τ) z K₀ M₀)
    (e : Proven f₀ z z' G l₀ L r₀₀) (u₀ : l₀.length ≤ t) (w₀ : Sums (deck n z)) :
    Story (shade n z) z z' (Dawn.reduce z' (Dawn.recorded l₀ (levels n z))) L G t := by
  have z₁ := formation q.level.listed e.axis.trail.right e.sums
  have z₂ : shade n z' = shade n z := by rw [shade,shade,q.tape]
  rw [z₂] at z₁
  exact ⟨e.axis,e.moved,launch e.axis.trail e.measures,formation p₀ e.axis.trail.left w₀,
    z₁,(recorded_size e.follows).trans_le u₀⟩

def head : Run.Row (Dawn.Job F) (Dawn.Landing F) := fun a b t =>
  let n := (printed a.1.1.1).1.1
  ∃ m : Mem ℕ, Dawn.Visit (a,levels n a.1.1.1) (b.1,m) t ∧
    b.2 = Dawn.reduce b.1 m ∧ ((n:ℝ) ≤ t) ∧ (((printed b.1).1.1:ℝ) ≤ t) ∧ 1 ≤ t

theorem pay_head : Run.Bill F (head (F:=F)) := by
  apply Run.Bill.uniform
  intro J a b V e
  choose m h u s t k using e
  have x := Paid.input (F:=F) (a:=a) (T:=V)
  have y := x.fst.fst.fst
  have z := (y.fst.fst.fst.fst.fst.fst.pair y).seq (pay_levels _ k s)
  have g := (x.pair z).seq (Dawn.pay_visit.paid h)
  let l := Fixed.var (F:=F) (X:=Dawn.Landing F)
  let r := Fixed.var (F:=F) (X:=Dawn.Landing F × ℕ)
  have p := g.seq (l.fst.fst.fst.fst.fst.fst.fst.payTab (.num 0)
    (Run.smaller (r.fst.snd.get r.snd) (r.fst.fst.snd.get r.snd).snd.fst) _ k t)
  exact (g.fst.pair p).congr fun i => Prod.ext rfl (u i).symm


end NR15.Journal
