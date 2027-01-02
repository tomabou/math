import NR15.Root.TaxRun
import NR15.Root.FareJump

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

abbrev charge (N Q R g G H m : ℕ) (ε : ℝ) (W : ℕ) :=
  Fare.score N Q G H m ε (Fare.exponent Q R g G W)

def Finish (M : Matrix (Plain I Y) (Plain I Y) F) (W : Finset I)
    (o : ∀ i,Y i) (rank : ∀ i,Y i → ℕ) (γ : Plain I Y → Bool) (id : Plain I Y → ℕ)
    (v : View F) (N Q R g G H L : ℕ) {ε : ℝ} (δ : 0 < ε) (S : Finset J)
    (s : Phase.Pair F) (h : Axis I Y → Axis I Y) (z u : Place (Axis I Y) F)
    (cache : Cache F) (p q spent bill width : ℕ)
    (J₁ : Job F (TF.Request F) (Loom.Package F)) (l : ℕ) : Prop :=
  let kit := Band.kit N Q G H
  let invoice := charge N Q R g G H (capacity v) ε
  let old := run v kit R g s z u cache p q true
  let d := deposit kit h (color γ) u p q
  ∃ a c U V t thin i f W' out n k,
    Phase.Progress M W U V o a c rank γ id v N R g ε S t thin (spent+i) (bill+f) ∧
    Volume R g o a t W' ∧ (t.1.1.1 < g → Board.Within (remaining M o a U) rank o a (W \ U) ∅) ∧
    width ≤ W' ∧
    Job.Path (advance δ J₁) live old out n k ∧ live out = false ∧ out.2.1.1 = t ∧ k ≤ l ∧
    (n:ℝ) ≤ Haul.balance kit (bank N Q R g G H ε W') (chamber v s) z.c cache +
      invoice W' l d i + ↑(factor N L*f:ℕ)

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

local notation "jp" => Band.kit N Q₀ G H₁
local notation "start" => run v jp R g s₀ u₄ u cache p₃ q₃

omit settings pe in
theorem Stage.idle (J₁ : Job F (TF.Request F) (Loom.Package F)) (δ : 0 < ε) (l : ℕ)
    (big : g ≤ s₀.1.1.1) :
    Finish M W o rank γ id v N Q₀ R g G H₁ L₀ δ H₀ s₀ h u₄ u cache p₃ q₃ sum bill W₀ J₁ l := by
  have off : live (start true) = false := by
    change (true && decide (s₀.1.1.1 < g)) = false
    simp [big.not_gt]
  refine ⟨a,c,U,V₀,s₀,thin,0,0,W₀,start true,0,0,st.progress,st.volume,
    fun x => (x.not_ge big).elim,le_rfl,.nil _,off,rfl,Nat.zero_le _,?_⟩
  have e := basis.setup st.volume.peak
  exact Fare.idle e ((Fare.context e).nonneg _ _ _)

theorem Pending.lost (l : ℕ) (y : s₀.1.1.1 < g) (q : j₀ = 0) :
    Finish M W o rank γ id v N Q₀ R g G H₁ L₀ δ H₀ s₀ h u₄ u cache p₃ q₃ sum bill W₀ J₁ (l+1) := by
  obtain ⟨rfl,d⟩ := pe.lose basis settings st q
  have on₀ : live (start true) = true := decide_eq_true y
  refine ⟨a,c,U,V₀,s₀,thin,0,0,W₀,start false,n+N,1,st.progress,st.volume,
    fun _ => d,le_rfl,.single on₀ (pe.halt settings st q),rfl,rfl,by omega,?_⟩
  have e := basis.setup st.volume.peak
  exact Fare.last (p:=p₃+p₀) (q:=q₃+q₀) e (pay_lose jp _ _ pe.path.motion)
    ((Fare.context e).escrow_nonneg cache' m) (pe.cost _ le_rfl st.volume.peak)

end NR15.Root.Board.Tax
