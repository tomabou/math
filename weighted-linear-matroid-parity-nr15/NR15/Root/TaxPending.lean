import NR15.Root.TaxRoom
import NR15.Root.TaxDrive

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

variable {t₀ : ℕ} {P₀ : Finset ℕ}
abbrev price (N Q R g G H m : ℕ) (ε : ℝ) (W : ℕ) :=
  Fare.ticket N Q G H m ε (Fare.exponent Q R g G W)
structure Pending (M : Matrix (Plain I Y) (Plain I Y) F) (W U : Finset I)
    (o a : ∀ i,Y i) (rank : ∀ i,Y i → ℕ) (γ : Plain I Y → Bool) (id : Plain I Y → ℕ)
    (v : View F) (N Q R g G H : ℕ) {ε : ℝ} (δ : 0 < ε) (s : Phase.Pair F)
    (h : Axis I Y → Axis I Y) (z u x : Place (Axis I Y) F) (cache cache' : Cache F)
    (p q p₀ q₀ width : ℕ) (J₁ : Job F (TF.Request F) (Loom.Package F))
    (P : Finset ℕ) (i : ℕ) (rep : Gate.Horizon.Report F) (m n t : ℕ) : Prop where
  path : March (remaining M o a U) h (priority I rank) (slot v id) (color γ)
    (namesOf Y (W \ U)) (world rank o a (W \ U)) N (valid rank o a (W \ U) id v)
    (chamber v s) u x p₀ q₀
  result : Haul.ChainEnd (remaining M o a U) h (priority I rank) (slot v id) (color γ)
    (namesOf Y (W \ U)) (world rank o a (W \ U)) N (valid rank o a (W \ U) id v)
    (chamber v s) (Band.kit N Q G H) u x p₀ q₀ i
  reply : Haul.Reply (Band.kit N Q G H) z x (chamber v s) (p+p₀) (q+q₀) P i rep m
  running : Running (Band.kit N Q G H) (bank N Q R g G H ε width)
    (Cargo.panel z.c) (consume v s z.c) cache'
  runs : (Drive.scan δ J₁ 5).Runs
    (((Haul.bundle (Band.kit N Q G H) (Cargo.panel z.c) (chamber v s),cache),u.c),p,q)
    (Haul.pulse (Haul.pace (Band.kit N Q G H) (chamber v s) z x p₀ q₀ cache') t false rep,p,q) n
  cost : ∀ W', width ≤ W' → Peak R g W' →
    (n:ℝ) + escrow (Band.kit N Q G H) (bank N Q R g G H ε W') cache' m ≤
    Haul.balance (Band.kit N Q G H) (bank N Q R g G H ε W') (chamber v s) z.c cache +
      price N Q R g G H (capacity v) ε W' (p+p₀) (q+q₀) P.card

variable (basis : Fare.Basis N Q₀ R g G H₁ ε)
    (settings : Phase.Settings N R g ε v H₀)
    (nc : NoCycle (remaining M o o ∅) rank o o)
    (st : Stage M W U V₀ o a c rank γ id v N Q₀ R g G H₁ L₀ ε H₀ s₀ h u₄ u cache
      p₃ q₃ thin sum bill W₀)

variable
    (sound : TF.Sound F J₁)
    (fund : 4*black v ≤ Q₀)

include basis settings st sound
theorem Stage.ask (δ : 0 < ε) :
    ∃ u₁ p₀ q₀ cache' P₀ i rep m n t,
      Pending M W U o a rank γ id v N Q₀ R g G H₁ δ s₀ h u₄ u u₁ cache cache'
        p₃ q₃ p₀ q₀ W₀ J₁ P₀ i rep m n t := by
  have f := st.drive basis settings le_rfl st.volume.peak
  obtain ⟨x,p,q,P,i,rep,m,n,t,cache',a,b,c,d,e,y⟩ := f.scan st.running δ sound
  refine ⟨x,p,q,cache',P,i,rep,m,n,t,a,b,c,d,e,?_⟩
  intro W' l u
  exact Fare.scan (g₀:=chamber v s₀) (P:=P) (p:=p₃+p) (q:=q₃+q)
    (basis.setup st.volume.peak) (basis.setup u) (basis.mono st.volume.peak l)
    (st.fits basis le_rfl st.volume.peak) settings.room y

end NR15.Root.Board.Tax
