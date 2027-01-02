import NR15.Root.BeginStart
import NR15.Root.FareIdle

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Begin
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

variable {φ : ℕ → Axis I Y} {d : ℕ}
    (w : Board.Setup M W o rank γ id v)
    (basis : Fare.Basis N Q₀ R g G H₁ ε)
    (settings : Phase.Settings N R g ε v H₀)
    (space : Space (total v) N Q₀ R L₀)
    (nc : NoCycle (remaining M o o ∅) rank o o)
    (size : (complex Y).card ≤ R)
    (named : Named (slot v id) (color γ) (namesOf Y (W \ ∅)) v (2*N+1) φ)
    (sound : TF.Sound F J₁)
local notation "jKit" => Band.kit N Q₀ G H₁
local notation "act" => stars I rank o
local notation "own₀" => Begin.owner I rank o
local notation "start" => Phase.opening v

def rounds (δ : 0 < ε) (J : Job F (TF.Request F) (Loom.Package F)) :
    Job F (Tax.Info F) (Phase.Pair F) :=
  (Begin.job δ J).seq <|
    (Job.step (fun x : Tax.Data F => (x,x.1.2.2)) (by circuit)).seq <|
      (Tax.cycle δ J).seq <| Job.step (fun x => x.2.1.1) (by circuit)
def operate (δ : 0 < ε) (J : Job F (TF.Request F) (Loom.Package F)) :
    Job F (Tax.Info F) (Phase.Pair F) :=
  Job.toggle (fun x => decide (0 < total x.1.1)) (by circuit) (rounds δ J)
    ((Job.step (fun x : Tax.Info F => x.1.1) (by circuit)).seq (Phase.beginJob F))

include w basis settings nc space size sound
set_option maxHeartbeats 1300000 in
theorem complete (δ : 0 < ε) :
    ∃ a c U V s₀ thin sum bill W' n,
      Phase.Progress M W U V o a c rank γ id v N R g ε H₀ s₀ thin sum bill ∧
      Tax.Volume R g o a s₀ W' ∧
      (s₀.1.1.1 < g → Board.Within (remaining M o a U) rank o a (W \ U) ∅) ∧
      (operate δ J₁).Runs (Tax.pack v jKit R g) s₀ n ∧
      (n:ℝ) ≤ Tax.charge N Q₀ R g G H₁ (capacity v) ε W' (g+3) (25*(N*Q₀)) sum +
        ↑(factor N L₀ * bill:ℕ) := by
  by_cases e : 0 < total v
  · obtain ⟨z,u,cache,n,st,d,job,fee⟩ :=
      start_run w basis settings space nc size sound δ e
    have pay := (Nat.mul_le_mul_left 4 (black_le w basis settings)).trans space.pay
    obtain ⟨a,c,U,V,s₀,thin,i,f,W',out,m,k,pr,vol,term,_,path,off,val,small,cost⟩ :=
      st.finish basis settings nc sound pay δ g (Nat.le_add_left ..)
    rw [zero_add,zero_add] at pr
    refine ⟨a,c,U,V,s₀,thin,i,f,W',n+(m+1),pr,vol,term,?_,
      Fare.merge (basis.setup vol.peak) d (fee _ vol.peak) cost⟩
    simp only [operate,Job.toggle,Tax.pack,e,decide_true,ite_true]
    let x := Tax.run v jKit R g start z u cache N Q₀ true
    exact ⟨x,(Begin.job δ J₁).mono job (Nat.le_add_right ..),(x,g),⟨rfl,by omega⟩,
      out,⟨off,m,k,path,small,Nat.le_add_left ..⟩,val.symm,by omega⟩
  have b : black v = 0 := by have := w.size;omega
  have n : bootFee v + 1 = 3 := by simp [bootFee,Nat.eq_zero_of_not_pos e,b]
  have stop : Board.Within (remaining M o o ∅) rank o o (W \ ∅) ∅ := by
    intro a r _ _ _ x u
    obtain ⟨i,h,_⟩ := mem_extra.mp u
    exact (e (lt_of_le_of_lt (Nat.zero_le _) (w.lt
      (show present W o (.inl (.inr i)) by trivial)))).elim
  refine ⟨o,o,∅,∅,start,0,0,0,1,bootFee v+1,
    Phase.Progress.start N R g ε H₀ w,Tax.origin basis,fun _ => stop,?_,?_⟩
  · simp only [operate,Job.toggle,Tax.pack,e,decide_false,Bool.false_eq_true,ite_false]
    exact ⟨v,⟨rfl,Nat.succ_pos _⟩,Phase.first_run⟩
  have p : 2 ≤ N := by have := basis.fit;have := basis.posQ;omega
  rw [n]
  exact le_trans (show ((3:ℕ):ℝ) ≤ (N:ℝ)+1 by exact_mod_cast (by omega : 3 ≤ N+1))
    (le_trans (Fare.score_low (basis.setup basis.origin))
      (le_add_of_nonneg_right (Nat.cast_nonneg _)))

end NR15.Root.Board.Begin
