import NR15.Root.CargoWalk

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
    {m n i j X r b t : ℕ} {ε : ℝ} {s s₀ : Stack}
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

variable (w : Rack K h ρ ι χ S U W N permit v R V H₀ e g c p₀ q₀)
    (u : Open K h ρ ι χ W Q N permit ε X r v)
    (f₀ : Fits K h S U W V e Q)
    (p : tick c + Q.card < cap c)
include w u f₀ p

variable {L₀ : List (Section I F)} {T₀ : Finset I}
variable (r₁ : TF.Sound F J) (δ₀ : 0 < ε)
include r₁ δ₀


omit r₁ δ₀ w u f₀ p in
def divide (δ : 0 < ε) (J : Job F (TF.Request F) (Loom.Package F)) :
    Job F ((Desk F × Stack) × Canvas F) (Canvas F) :=
  ((Cargo.split F δ).along Prod.fst (by circuit)).seq <|
    (Job.step (fun x => ((x.1.1.1,x.2),x.1.2)) (by circuit)).seq (batch δ J)

theorem Rack.divide (unit : AllOrNone h Q) (list : Vault.Pointed ι Q s) (a : Q.Nonempty) :
    ∃ c' R' V' H' e' g',
      (Cargo.divide δ₀ J).Runs ((v,s),c) c' (bid v.1.2 X χ Q+1) ∧
      Rack K h ρ ι χ (S ∪ Q) U W N permit v R' V' H' e' g' c'
        (p₀+Q.card) (q₀+(dark χ Q).card) ∧
      Flow v.1.2 c c' Q.card (rich h χ Q).card ∧
      Successor h (Q.card/2) R V V' e e' := by
  have y := f₀.yard.sub (show Q ⊆ S ∪ Q from subset_union_right) unit
  obtain ⟨A,L,d,order,print,tone⟩ := u.office.split (u.capped f₀ a) f₀.size y list δ₀
  have z : Written ι A 0 L := written (by rw [zero_add,print.1])
    (fun k h => by rw [zero_add];exact print.2 _ h)
  obtain ⟨c',R',V',H',e',g',k,r⟩ := w.walk u f₀ p r₁ δ₀ order z tone rfl
  rw [←print.1] at k
  exact ⟨c',R',V',H',e',g',⟨(((v,s),c),A),⟨rfl,(Cargo.split F δ₀).mono d (Nat.le_succ _)⟩,
    ((v,A),c),⟨rfl,Nat.succ_pos _⟩,run_batch k⟩,r⟩


end NR15.Root.Cargo
