import NR15.Bank.Receipt

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bank

open NR15.Ridge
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
  {r : NR53.Repair.Actual.Middle.Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {a b c : Deck F n} {d t o : ℕ} {u y : Fin n → F} {i₀ : Fin n}
  {p s : Fin n → ℤ} {L : Set (Fin n)} {h h' : Fin n → Pile F} {P₀ : FamilyOut F (Fin n)}
  {l₀ : List (Cabinet F)}
variable {δ μ : Fin n → ℕ}
open Classical
variable {w : Look A z P}
variable {L₁ L₂ : List (Stroke F n)} {r₀ : Stroke F n}
variable {π ρ σ γ : Fin n → ℤ} {χ : Fin n → Bool}
open NR15.Crown NR15.Handoff
variable {S E : Set (Fin n)} {g g' : Fin n → Fin n}
  {ξ η : ℕ → Fin n → F} {m₀ : Mem ℕ}

variable {V W : ℕ → Fin n → F} {w₀ : Add r δ μ o ξ η}

variable {goal : Target F X n} {a₀ a₁ a₂ : Old F n} {b₀ b₁ b₂ : New F n}
  {P₁ : Page} {m₁ m₂ : Mem ℕ} {G₁ G₂ : Matrix (Fin n) (Fin n) F}


abbrev Input (F : Type) := (Page × Cabinet F) × Grid F × Grid F × ℕ

def job (a : Input F) :=
  let p := a.1.1
  let z := a.1.2
  let n := (Repair.printed z).1.1
  Crown.job p.1 (plug z (signal n a.2.2.2 p.1 a.2.2.1)) a.2.1 0 p.2.1 p.2.2

def RunOne : Run.Row (Input F) (Dawn.Landing F) := fun a b t =>
  Journal.head (job a) b t

theorem pay_job (a : ι → Input F) (h₁ : Budget price)
    (t₁ : ∀ i, (((Repair.printed (a i).1.2).1.1):ℝ) ≤ price i) :
    Paid F a (fun i => job (a i)) price := by
  have x := Fixed.var (F:=F) (X:=Input F)
  have y := Fixed.var (F:=F) (X:=Input F × ℕ)
  have n₀ := x.fst.snd.fst.fst.fst.fst.fst.fst
  have m₀ := n₀.payTab (.lit 0) ((y.fst.fst.fst.fst.get y.snd).branch
    ((y.fst.snd.snd.fst.get y.snd).get y.fst.snd.snd.snd) (.lit 0)) a h₁ t₁
  have w := Paid.input (F:=F) (a:=a) (T:=price)
  have p := w.fst.fst
  have z := w.fst.snd
  have e := (Fixed.num (F:=F) (X:=Input F) 0).paid a h₁
  have j := (z.fst.fst.pair (e.pair (m₀.thenFixed Fixed.var.empty h₁))).pair z.snd
  exact (((j.pair w.snd.fst).pair (e.pair p.snd)).pair p.fst)

theorem pay_one : Run.Bill F (RunOne (F:=F)) := by
  apply Run.Bill.uniform
  intro J a b t e
  have q : ∀ i, Journal.head (job (a i)) (b i) (t i) := e
  choose m _ _ h _ g using q
  exact (pay_job a g h).seq (Journal.pay_head.paid e)


end NR15.Bank
