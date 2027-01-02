import NR15.Root.TaxFinish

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

include basis settings st nc sound fund
set_option maxHeartbeats 1200000 in
theorem Stage.finish (δ : 0 < ε) (l : ℕ) (q : g ≤ s₀.1.1.1 + l) :
    Finish M W o rank γ id v N Q₀ R g G H₁ L₀ δ H₀ s₀ h u₄ u cache p₃ q₃ sum bill W₀ J₁ l := by
  induction l generalizing U V₀ a c thin sum bill h u₄ u cache p₃ q₃ s₀ W₀ with
  | zero =>
    exact st.idle basis J₁ δ 0 q
  | succ l ih =>
    by_cases y : s₀.1.1.1 < g
    · obtain ⟨u₁,p₀,q₀,cache',P₀,k,rep,m,n,t,pe⟩ := st.ask basis settings sound δ
      cases k with
      | zero => exact pe.lost basis settings st l y rfl
      | succ k =>
        obtain ⟨u₂,p₁,q₁,Q,i,x,P,H,b,Z,r,w,d⟩ := pe.win basis settings st rfl
        obtain ⟨s₁,u₅,u₆,new,p₄,q₄,W₁,h',c₁,U₁,thin₁,L,T,
          st₁,one,le,pi,pay,step,rate⟩ :=
          st.commit basis settings nc sound fund pe w d r rfl y
        obtain ⟨a',c',U',V',t',thin',j,f,W',out,n',k',pr,vol,term,z,path,off,val,small,endc⟩ :=
          ih st₁ (by omega)
        rw [add_assoc sum] at pr
        rw [add_assoc bill] at pr
        have next := pe.advance settings st (Nat.succ_pos _) step
        let kit := Band.kit N Q₀ G H₁
        have on₀ : live (Tax.run v kit R g s₀ u₄ u cache p₃ q₃ true) = true := by
          change (true && decide (s₀.1.1.1 < g)) = true
          simp [y]
        refine ⟨a',c',U',V',t',thin',(changes a b).card+j,L+f,W',out,_,k'+1,
          pr,vol,term,le.trans z,.more on₀ next path,off,val,Nat.succ_le_succ small,?_⟩
        exact Fare.jump (m:=capacity v) (t:=l) (ur:=L) (f:=factor N L₀)
          (j:=(changes a b).card) (l:=j) (b:=f)
          (basis.setup vol.peak) pay pi (pe.cost W' (le.trans z) vol.peak)
          (rate W' z vol.peak) endc
    exact st.idle basis J₁ δ (l+1) (Nat.le_of_not_gt y)


end NR15.Root.Board.Tax
