import NR15.Root.ExitCover

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Exit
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



variable {z₀ : Last.Answer} {d : Bool} {V : Finset I}
    (r : Record M W U o a rank γ id v y₀)

variable {g Q₀ Y₀ H₁ W₀ W₁ : ℕ} {C : ℝ} {J₂ : Job F (Last.Request F) Last.Answer}
    (basis : Fare.Basis N Q₀ R g G H₁ ε) (settings : Phase.Settings N R g ε v H₀)
    (service : Last.Sound J₂ ε C) (vol : Tax.Volume R g o a s₀ W₀)
    (pr : Phase.Progress M W U V o a c rank γ id v N R g ε H₀ s₀ thin sum bill)
    (units : W.card ≤ R)
    (close : s₀.1.1.1 < g → Board.Within (remaining M o a U) rank o a (W \ U) ∅)

variable {L₀ : ℕ} {J₁ : Job F (TF.Request F) (Loom.Package F)}
    (w : Board.Setup M W o rank γ id v)
    (space : Begin.Space (total v) N Q₀ R L₀)
    (nc : NoCycle (remaining M o o ∅) rank o o)
    (size : (Begin.complex Y).card ≤ R)
    (sound : TF.Sound F J₁)

def complete (δ : 0 < ε) (J : Job F (TF.Request F) (Loom.Package F))
    (T : Job F (Last.Request F) Last.Answer) : Job F (Tax.Info F) Port.Answer :=
  ((Begin.operate δ J).along (fun x => x) Fixed.var).seq <|
    (Job.step (fun x : Tax.Info F × Phase.Pair F => ((x.1.1.1,x.1.2.2),x.2.1))
      (by circuit)).seq (job δ T)

include settings basis service units w space nc size sound
set_option maxHeartbeats 1200000 in
theorem result (δ : 0 < ε) :
    ∃ a c U V s₀ thin sum bill W' y n,
      Done M W o rank id g a y ∧
      Phase.Progress M W U V o a c rank γ id v N R g ε H₀ s₀ thin sum bill ∧
      Tax.Volume R g o a s₀ W' ∧
      (complete δ J₁ J₂).Runs (Tax.pack v (Band.kit N Q₀ G H₁) R g) y n ∧
      (n:ℝ) ≤ Tax.charge N Q₀ R g G H₁ (capacity v) ε W' (g+4) (32*(N*Q₀)) sum +
        ↑(Gallery.factor N L₀ * bill:ℕ) + C * (R:ℝ)^(2+ε) * Real.sqrt (g+1) := by
  obtain ⟨a,c,U,V,s₀,thin,i,f,W',n,pr,vol,term,path,cost⟩ :=
    Begin.complete w basis settings space nc size sound δ
  obtain ⟨y,t,h,run,b⟩ := run settings service pr units term δ
  let x := Tax.pack v (Band.kit N Q₀ G H₁) R g
  refine ⟨a,c,U,V,s₀,thin,i,f,W',y,n+t,h,pr,vol,
    ⟨(x,s₀),⟨rfl,(Begin.operate δ J₁).mono path (Nat.le_add_right ..)⟩,
      ((v,g),s₀.1),⟨rfl,(Begin.operate δ J₁).pos path |>.trans_le (Nat.le_add_right ..)⟩,
      (job δ J₂).mono run (Nat.le_add_left ..)⟩,?_⟩
  rw [Nat.cast_add]
  linarith only [cover basis settings vol pr,cost,b]


end NR15.Root.Board.Exit
