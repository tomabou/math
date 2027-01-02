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


abbrev Report (F : Type) := (ℕ × Cabinet F) × Dawn.Landing F
abbrev Packet (F : Type) := (Scale × Box) × Report F × Grid F

def task (v : Packet F) : Rim.Job F :=
  let s := v.2.1
  let n := s.1.1
  Rim.task v.1.1 (showGlass n s.1.2 s.2.2) (showGlass n s.2.1 s.2.2)
    (leaves n s.2.1) v.2.2 v.1.2.1.1 v.1.2.1.2 v.1.2.2.1 v.1.2.2.2

def applyTo (v : Packet F) := Compact.send (task v)

def PaidAt (δ : ℝ) (v : Packet F) (t : ℝ) :=
  (v.2.1.1.1:ℝ) ≤ t ∧ ∃ N D, Compact.Ready δ (task v) N D t

theorem pay_apply (d₀ : 0 < δ) (v : ι → Packet F) (e : ∀ i, PaidAt δ (v i) (T i)) :
    Paid F v (fun i => applyTo (v i)) T := by
  choose N D y using fun i => (e i).2
  have b₀ : Budget T := fun i => (Shear.area_one _ _).trans (y i).box
  have r₁ := fun i => (e i).1
  have x := Paid.input (F:=F) (a:=v) (T:=T)
  have z := x.snd.fst
  have h := (z.fst.pair z.snd.snd).seq (pay_show _ b₀ r₁)
  have m := z.fst.fst.pair z.snd.fst
  have g := (m.pair z.snd.snd).seq (pay_show _ b₀ r₁)
  have p := m.seq (pay_leaves _ b₀ r₁)
  have s : Paid F v (fun i => task (v i)) T :=
    x.fst.snd.pair ((x.fst.fst.pair g).pair (h.pair (p.pair x.snd.snd)))
  exact s.seq (Compact.pay_send d₀ _ N D y)


end NR15.Journal
