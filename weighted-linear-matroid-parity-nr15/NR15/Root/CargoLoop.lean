import NR15.Root.CargoTail

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Cargo
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Display Pile
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K : Matrix I I F} {S U W Q : Finset I} {h : I → I} {χ : I → Bool} {ι ρ : I → ℕ}
    {x y : I} {f : I → F} {L : Flag.Sequence I F}
    {A : Flag.Inventory F} {j₀ : Flag.Label F} {q : Section I F}
    {m n i j X p r b t : ℕ} {ε : ℝ} {s s₀ : Stack}
    {wire : Wires.Flagged F} {own values : Mem ℕ} {paint : Mem Bool} {control : Mem F}
    {D : Port.Factors F} {J : Job F (TF.Request F) (Loom.Package F)} {l : List I}

variable {v : Desk F} {s₁ : Stack} {δ : 0 < ε} 

variable {B C : Gate.Board} {Y Y' : Display.Cards F} {z z' : Carrier.Notes F}
    {places : ℕ → Gate.Place} {G H : Finset ℕ}
open Hall Carrier

variable {N r₀ p₀ q₀ p₁ q₁ p₂ q₂ : ℕ} {a : ℕ} {D₁ : Gate.Board}
    {permit : ℕ → Finset I → Prop}
    {R V H₀ R' V' H' G' : Finset ℕ}
    {e e' : ℕ → Role I F} {g g' : ℕ → ℕ} {d : Deck}

variable {c c' c'' : Canvas F}

abbrev Scroll (F : Type) := (Desk F × Flag.Inventory F) × ℕ × Canvas F
def enabled (x : Scroll F) := decide (x.2.1 < x.1.2.1)
def start (v : Desk F) (A : Flag.Inventory F) (n : ℕ) (c : Canvas F) :
    Scroll F := ((v,A),n,c)

def advance (δ : 0 < ε) (J : Job F (TF.Request F) (Loom.Package F)) :
    Job F (Scroll F) (Scroll F) :=
  ((send δ J).along (fun x => ((x.1.1,x.1.2.2 x.2.1),x.2.2)) (by circuit)).seq
    (Job.step (fun x => (x.1.1,x.1.2.1+1,x.2)) (by circuit))

def batch (δ : 0 < ε) (J : Job F (TF.Request F) (Loom.Package F)) :
    Job F ((Desk F × Flag.Inventory F) × Canvas F) (Canvas F) :=
  (Job.step (fun x => (start x.1.1 x.1.2 0 x.2,x.1.2.1)) (by circuit)).seq <|
    ((advance δ J).loop enabled (by circuit)).seq (Job.step (fun x => x.2.2) (by circuit))

inductive Written (ι : I → ℕ) (A : Flag.Inventory F) : ℕ → List (Section I F) → Prop where
  | nil : Written ι A A.1 []
  | cons {k : ℕ} {q : Section I F} {L : List (Section I F)} (p : k < A.1)
      (d : Spells ι q (A.2 k)) (h : Written ι A (k+1) L) : Written ι A k (q::L)

variable {L₀ : List (Section I F)}

theorem written (p : A.1 = n + L₀.length)
    (d : ∀ k (u : k < L₀.length), Spells ι L₀[k] (A.2 (n+k))) :
    Written ι A n L₀ := by
  induction L₀ generalizing n with
  | nil =>
    rw [List.length_nil,add_zero] at p
    rw [←p]
    exact .nil
  | cons q L ih =>
    rw [List.length_cons] at p
    refine .cons (by omega) (by simpa using! d 0 (by simp)) (ih (by omega) ?_)
    intro k u
    rw [show n+1+k = n+(k+1) by omega]
    exact d (k+1) (by simpa using u)

theorem run_batch (w : Job.Path (advance δ J) enabled (start v A 0 c)
    (start v A A.1 c') b A.1) :
    (batch δ J).Runs ((v,A),c) c' (b+1) :=
  ⟨(start v A 0 c,A.1),⟨rfl,Nat.succ_pos _⟩,
    start v A A.1 c',⟨decide_eq_false (lt_irrefl _),_,_,w,le_rfl,le_rfl⟩,⟨rfl,Nat.succ_pos _⟩⟩

theorem run_advance (z : (send δ J).Runs ((v,A.2 i),c) c' b) :
    (advance δ J).Runs (start v A i c) (start v A (i+1) c') b :=
  ⟨(start v A i c,c'),⟨rfl,z⟩,⟨rfl,(send δ J).pos z⟩⟩

end NR15.Root.Cargo
