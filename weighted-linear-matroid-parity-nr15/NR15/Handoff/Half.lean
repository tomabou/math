import NR15.Handoff.Twin

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Handoff

open NR53 Matrix Finset NR53.Wedge NR53.Phys NR53.Front NR53.Repair
open NR15.Ridge NR15.Volume NR15.Journal
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d t H N h J u l b k j₀ i₀ : ℕ}
 {i j a : Fin n} {S C U : Set (Fin n)} {g g' : Fin n → Fin n}
 {G K : Matrix (Fin n) (Fin n) F} {x y : Fin n → F} {γ : Fin n → Bool}
 {A B V W : Grid F} {p : Mouth.Scale} {z z' : Cabinet F} {f : Mem Bool} {r : Ids}
 {ι : Type*} {T : ι → ℝ} {δ : ℝ}

variable {χ : Fin n → Bool} {X : List (Fin n)} {κ : Spin.Archive F (Fin n)} {c : Deck F n}
  {σ : Fin n → ℤ} {L L' : List (Stroke F n)} {m₀ : Mem ℕ} {v : ℝ}

variable {Y : ℕ → Fin n → F} {Q b₀ : ℕ}
variable {s : Call F}


abbrev Step (F : Type) := ((Call F × ℕ × ℕ) × Mem Bool) × Grid F × Grid F

def change (s : Call F) (b d : ℕ) (f : Mem Bool) (a : Grid F × Grid F) : Step F :=
  (((s,b,d),f),a)

def piece (u : Step F) := ask u.1.1.1 u.1.1.2.1 u.1.1.2.2 u.2.1

def turn (u : Step F) : Grid F × Grid F :=
  let A := applyTo (piece u)
  (copy u.1.2 u.1.1.2.1 u.1.1.2.2 A u.2.2,A)

structure Good (δ : ℝ) (u : Step F) (v : ℝ) : Prop where
  pos : 1 ≤ v
  size : (u.1.1.2.1:ℝ) ≤ v
  amount : (u.1.1.2.2:ℝ) * (ids u.1.2 u.1.1.2.1).1 ≤ v
  fee : PaidAt δ (piece u) v

theorem pay_turn (d₀ : 0 < δ) (a₀ : ι → Step F) (y₀ : ∀ i, Good δ (a₀ i) (T i)) :
    Paid F a₀ (fun i => turn (a₀ i)) T := by
  have g₀ : Budget T := fun i => (y₀ i).pos
  have x := Paid.input (F:=F) (a:=a₀) (T:=T)
  have y := (x.fst.fst.pair x.snd.fst).seq (pay_use d₀ _ g₀ (fun i => (y₀ i).fee))
  have e := ((x.fst.snd.pair x.fst.fst.snd).pair (y.pair x.snd.snd)).seq
    (pay_copy _ g₀ (fun i => (y₀ i).size) (fun i => (y₀ i).amount))
  exact e.pair y


end NR15.Handoff
