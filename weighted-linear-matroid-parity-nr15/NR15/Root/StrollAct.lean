import NR15.Root.StrollMeta

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Stroll
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Cargo Marks
open Display Pile
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K : Matrix I I F} {S U W Q : Finset I} {h : I → I} {χ : I → Bool} {ι ρ : I → ℕ}
    {x y : I} {f : I → F} {L : Flag.Sequence I F}
    {A : Flag.Inventory F} {j₀ : Flag.Label F} {q : Section I F}
    {m n i j X r b t : ℕ} {ε : ℝ} {s s₀ : Stack}
    {wire : Wires.Flagged F} {own values : Mem ℕ} {paint : Mem Bool} {control : Mem F}
    {D : Port.Factors F} {J : Job F (TF.Request F) (Loom.Package F)} {l : List I}

variable {v : Desk F} {s₁ : Stack} {δ : 0 < ε} 

variable {B C : Gate.Board} {Y Y' : Display.Cards F} {z z' : Carrier.Notes F}
    {places : ℕ → Gate.Place} {G H : Finset ℕ}
open Hall Carrier

variable {N r₀ p₀ q₀ p₁ q₁ p₂ q₂ : ℕ} {D₁ : Gate.Board}
    {permit : ℕ → Finset I → Prop}
    {R V H₀ R' V' H' G' : Finset ℕ}
    {e e' : ℕ → Role I F} {g g' : ℕ → ℕ}

variable {c c' c'' : Canvas F}


variable {a₀ a₁ a₂ : Gate.Tape} {δ₁ : Gate.Verdict} {mask : Mem Bool}

variable {d₀ d₁ d₂ : Diary F} {ends : Bool → I} {k : ℕ}

open Marks
variable {P P' : Finset ℕ}


variable {a b₀ a₁' a₂' : Place I F}

abbrev Entry (F : Type) := (Desk F × Canvas F) × Diary F × Look
abbrev Slate (F : Type) := Canvas F × Diary F

def memo (F : Type) [Field F] [DecidableEq F] : Job F (Entry F) (Slate F) :=
  ((Cargo.order F).along (fun x => (x.1.1,x.2.2.1,x.2.2.2.1.1)) (by circuit)).seq <|
    ((Job.fast _ _ Marks.quick_add).along (fun x =>
      (x.1.1.2,x.1.1.1.2.1,x.1.2.2.2.1.1,x.2,x.1.2.1)) (by circuit)).seq <|
      Job.step (fun x => (x.1.1.1.2,x.2)) (by circuit)

def split (δ : 0 < ε) (J : Job F (TF.Request F) (Loom.Package F)) :
    Job F (Entry F) (Slate F) :=
  ((Cargo.divide δ J).along (fun x => ((x.1.1,x.2.2.1),x.1.2)) (by circuit)).seq <|
    Job.step (fun x => (x.2,x.1.2.1)) (by circuit)

def act (δ : 0 < ε) (J : Job F (TF.Request F) (Loom.Package F)) :
    Job F (Entry F) (Slate F) :=
  ((Job.fast _ _ quick_pop).along (fun x => x.1.2) (by circuit)).seq <|
    (Job.step (fun x => ((x.1.1.1,x.2),x.1.2)) (by circuit)).seq <|
      Job.toggle (fun y => y.2.2.2.1.2) (by circuit) (memo F) (split δ J)

def work (m X p q : ℕ) := 2 * tariff m X p q
theorem work_add :
    work m X (p₀+p₁) (q₀+q₁) = work m X p₀ q₀ + work m X p₁ q₁ := by
  unfold work tariff
  ring

theorem charge (y : Cargo.Capped ε X r v χ Q) :
    bid v.1.2 X χ Q + 1 ≤ work v.1.2 X Q.card (rich h χ Q).card := by
  have z : bid v.1.2 X χ Q ≤ tariff v.1.2 X Q.card (rich h χ Q).card :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ dark_le) _)
  have := y.plus
  unfold work
  omega

variable {look : Look}

theorem run_act (j : touched c+1 ≤ n)
    (d : if look.2.1.2 then (memo F).Runs ((v,pop c),d₀,look) (c',d₁) n
      else (split δ J).Runs ((v,pop c),d₀,look) (c',d₁) n) :
    (act δ J).Runs ((v,c),d₀,look) (c',d₁) n :=
  ⟨(((v,c),d₀,look),pop c),⟨rfl,rfl,j⟩,
    ((v,pop c),d₀,look),⟨rfl,(Nat.succ_pos _).trans_le j⟩,d⟩

theorem run_memo (k :
    (Cargo.order F).Runs (v,look.1,look.2.1.1) s n) (b : s.1+2 ≤ n) :
    (memo F).Runs ((v,c),d₀,look) (c,Marks.add c v.2.1 look.2.1.1 s d₀) n :=
  ⟨(((v,c),d₀,look),s),⟨rfl,k⟩,
    ((((v,c),d₀,look),s),Marks.add c v.2.1 look.2.1.1 s d₀),⟨rfl,rfl,b⟩,rfl,by omega⟩

theorem run_split (k : (Cargo.divide δ J).Runs ((v,look.1),c) c' n) :
    (split δ J).Runs ((v,c),d₀,look) (c',d₀) n :=
  ⟨(((v,c),d₀,look),c'),⟨rfl,k⟩,rfl,(Cargo.divide δ J).pos k⟩

end NR15.Root.Stroll
