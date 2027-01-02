import NR15.Root.TaxPending

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Tax
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}
open Stroll Marks Port Gate.Track
variable [DecidableEq F] {γ : Plain I Y → Bool} {id : Plain I Y → ℕ}
    {v : Port.View F} {y₀ y₁ : Port.Answer} {s t : Stack}
    {l n m : ℕ} {D₀ D₁ : Port.Factors F} {A L : Grid F} {ε : ℝ}
    {N R G X₀ k₀ k₁ p₀ q₀ p₁ q₁ p₂ q₂ : ℕ}
    {kit : Kit} {level : Level} {cache cache' : Cache F} {rep : Gate.Horizon.Report F}
    {P H : Finset ℕ} {H₀ : Finset J} {V₀ : Finset I}
    {u u₁ u₂ u₃ : Place (Axis I Y) F} {j₀ : ℕ}
    {δ : 0 < ε} {s₀ : Phase.Pair F} {bench : Cargo.Desk F}

variable {thin sum bill : ℕ}


open Fare
variable {g Q₀ Y₀ H₁ W₀ W₁ : ℕ} {U₁ : Finset I} {c₁ : ∀ i, Y i}

variable {s₁ : Phase.Pair F} {thin₁ sum₁ bill₁ : ℕ}
    {p₃ q₃ p₄ q₄ L₀ : ℕ} {u₄ u₅ u₆ : Place (Axis I Y) F}
    {J₁ : Job F (TF.Request F) (Loom.Package F)}
open Gallery

variable (basis : Fare.Basis N Q₀ R g G H₁ ε)
    (settings : Phase.Settings N R g ε v H₀)
    (nc : NoCycle (remaining M o o ∅) rank o o)
    (st : Stage M W U V₀ o a c rank γ id v N Q₀ R g G H₁ L₀ ε H₀ s₀ h u₄ u cache
      p₃ q₃ thin sum bill W₀)

variable {t₀ : ℕ} {P₀ : Finset ℕ}
    (sound : TF.Sound F J₁)
    (fund : 4*black v ≤ Q₀)

variable (pe : Pending M W U o a rank γ id v N Q₀ R g G H₁ δ s₀ h u₄ u u₁ cache cache'
    p₃ q₃ p₀ q₀ W₀ J₁ P₀ j₀ rep m n t₀)
include basis settings st pe

theorem Pending.lose (q : j₀ = 0) :
    P₀ = ∅ ∧ Board.Within (remaining M o a U) rank o a (W \ U) ∅ := by
  subst j₀
  have r := st.drive basis settings le_rfl st.volume.peak
  rcases Haul.classify pe.reply with ⟨_,rfl,y⟩|⟨_,_,u,_⟩
  · rcases pe.result with ⟨_,e⟩|⟨_,_,_,_,_,_,_,z,_⟩
    · exact ⟨rfl,e ▸ (Scope.fail pe.path st.scope (r.print pe.path.stop) pe.reply.settled y).within⟩
    exact (Nat.zero_ne_add_one _ z).elim
  exact (Nat.zero_ne_add_one _ u).elim

theorem Pending.win (q : j₀ = k₀+1) :
    ∃ u₂ : Place (Axis I Y) F, ∃ p₁ q₁ Q i x P H b Z, P₀ = Pipe.plus u₂.g P ∧
      Gallery.Accepted M W U o a rank γ id v s₀ h N (Band.kit N Q₀ G H₁)
        u u₂ u₁ p₁ q₁ p₀ q₀ Q i x P H rep k₀ m ∧
      Delivered (remaining M o a U) rank o a u₂.S (W \ U) u₂.V u₂.e i x P b Z := by
  subst j₀
  have r := st.drive basis settings le_rfl st.volume.peak
  obtain ⟨a,p,q,Q,i,x,P,H,t,u⟩ := Scope.won r.desk r.permitAll st.scope pe.result pe.reply
  obtain ⟨b,Z,z⟩ := u.hit.claim.chosen
  exact ⟨a,p,q,Q,i,x,P,H,b,Z,t,u,z⟩

end NR15.Root.Board.Tax
