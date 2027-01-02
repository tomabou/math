import NR15.Root.ExitResult
import NR15.Root.MeasureCast
import NR15.Root.MeasureJob

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Solve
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




open Measure NR15.Cost
variable {I₁ : Type} [Fintype I₁] [DecidableEq I₁]
    {M₀ : Type} [AddCommGroup M₀] [Module F M₀]
    {L₁ : ∀ i,Y i → Finset I₁} {owner : I₁ → J}
    {raw : J → Finset I₁ → M₀} {u₀ : ∀ i,Y i → M₀} {mass : J → ℕ}
    {d g W₀ W₁ : ℕ} {V : Finset I} {C ε₀ : ℝ}
    {J₁ : Job F (TF.Request F) (Loom.Package F)} {J₂ : Job F (Last.Request F) Last.Answer}
    (data : Phase.Plan F owner raw u₀ L₁ rank mass d R g)
    (spec : Good N R g ε)
    (setup : Board.Setup M W o rank γ id v)
    (units : W.card ≤ R)
    (nc : NoCycle (remaining M o o ∅) rank o o)
    (size : (Begin.complex Y).card ≤ R)
    (wide : total v ≤ N)
    (low : 2*black v+1 ≤ R)
    (sound : TF.Sound F J₁)
    (hc : 0 < C) (service : Last.Sound J₂ ε C)

def job (δ : 0 < ε) (J : Job F (TF.Request F) (Loom.Package F))
    (T : Job F (Last.Request F) Last.Answer) : Job F (Measure.Request F) Port.Answer :=
  (Measure.start F ε).seq (Exit.complete δ J T)

include data spec setup units nc size wide low sound hc service
set_option maxHeartbeats 1800000 in
theorem run (δ : 0 < ε) (slack : ε ≤ ε₀) :
    ∃ y a n,
      Exit.Done M W o rank id g a y ∧
      (job δ J₁ J₂).Runs ((v,N),R,g) y n ∧
      (n:ℝ) ≤ Measure.constant C * N * (logFactor N:ℝ)^15 * (R:ℝ)^ε₀ *
        Phase.budget d R g (Slots.join owner L₁ a).card := by
  have settings := Phase.prepared data spec.scale low (spec.room_up wide)
  obtain ⟨a,c,U,V,P,z,r,b,W',y,n,done,pr,vol,run,time⟩ :=
    Exit.result spec.basis settings service units setup (spec.space wide) nc size sound δ
  refine ⟨y,a,n+(up N+1),done,
    ⟨Measure.ready ((v,N),R,g),⟨spec,rfl,Nat.le_add_left ..⟩,
      (Exit.complete δ J₁ J₂).mono run (Nat.le_add_right ..)⟩,?_⟩
  rw [Nat.cast_add]
  apply le_trans _ (spec.cast hc slack)
  apply spec.bound
  have q := pr.walk.charged data.dict data.pay
  have y₁ := pr.walk.total.trans (Nat.mul_le_mul_right _ pr.capNow)
  have heavy : R ≤ g^5 → (R:ℝ)*Real.sqrt (g:ℝ)+Real.sqrt (R:ℝ)*r ≤
      5*rootRate d 0 R g + Real.sqrt (R:ℝ)*(Slots.join owner L₁ a).card := by
    intro x
    have w : ∑ i, mass i ≤ 1*R := by have := data.budget;omega
    have f := Slots.rc3 spec.scale.pos.le spec.scale.rounds
      (spec.scale.cap.trans (by omega)) pr.capNow w data.dict data.weights pr.walk x
    norm_num at f
    exact f
  have bound := Phase.allowance spec.scale q pr.capNow
    (pr.walk.weighted data.dict data.weights) heavy
  have amount : (b:ℝ) ≤ 4096*Mileage.unit (up N) R ε *
      Phase.budget d R g (Slots.join owner L₁ a).card := by
    refine (pr.bound_bill spec.scale.rounds).trans ?_
    have f := mul_le_mul_of_nonneg_left bound (Mileage.unit_nonneg (up N) R ε)
    linarith only [f]
  exact time.trans (add_le_add (add_le_add (spec.charge (m:=capacity v) settings.room
    vol.peak q vol.bound y₁ heavy)
      (spec.phase amount)) (spec.last hc.le))

end NR15.Root.Board.Solve
