import NR15.Root.GalleryJob

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Gallery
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

variable (w : Accepted M W U o a rank γ id v s₀ h N kit u u₂ u₁ p₁ q₁ p₀ q₀ Q i x P H rep k₀ m)
include w

variable (d : Delivered (remaining M o a U) rank o a u₂.S (W \ U) u₂.V u₂.e i x P b Z)
    (pre : Phase.Seen M W U o a rank γ id v s₀.1)
    (nc : NoCycle (remaining M o o ∅) rank o o)
include d pre
local notation "kT" => assign ((v,u₁.c),u₁.d,rep)
local notation "tT" => Turn.ticket R G v s₀ kT
local notation "yT" => Turn.newValue v s₀ kT
local notation "B₀" => keepAt u₁ (Prod.snd (Prod.fst (Prod.snd rep)))
local notation "beforeK" => remaining M o a U
local notation "afterK" => remaining M o b (U ∪ Z)
local notation "toS" => activeSet rank o b u₂.S
local notation "toH" => activeOwner rank o b u₂.S
local notation "toW" => (toS ∪ namesOf Y ((W \ U) \ Z))
local notation "points" => pair (pivot I o a i) x
local notation "ι" => slot v id
local notation "shade" => color γ

open Display
local notation "io" => ((v,B₀,Cargo.book u₁.c),(yT,Turn.fromTicket kT),u₂.c)
local notation "wires" => Hall.rewired toS u₂.e P u₂.V
local notation "prev" => consume v s₀ u₁.c
local notation "fresh" => steer (engine io)
local notation "aim" => Hall.redirected beforeK toS u₂.e P u₂.V
local notation "afterV" => Hall.retained toS u₂.e P u₂.V
local notation "afterR" => Hall.survivors toS u₂.e P u₂.R u₂.V
local notation "afterE" => Hall.current toH toS u₂.e P
variable {z' : Carrier.Notes F} {D' : Port.Factors F} {mask : Mem Bool}
    (hz : z'.1 = (Cargo.notes u₂.c).1)
    (hd : Display.Printed (remaining M o b (U ∪ Z))
      (activeSet rank o b u₂.S ∪ namesOf Y ((W \ U) \ Z)) (slot v id) (color γ)
      (capacity v) (Cargo.mass u₂.c) z' D')
    (p' : Phase.Period M W U V₀ o a c rank γ id v s₀)

open Hall
variable {J' : Finset ℕ}
local notation "axis₁" => axesNext toH toS u₂.e P u₂.V J'
local notation "rows₁" => rowsNext toH toS u₂.e P u₂.R u₂.V J'
local notation "cols₁" => liveNext toH toS u₂.e P u₂.V J'
local notation "units₁" => namesOf Y (W \ (U ∪ Z))
local notation "world₁" => world rank o b (W \ (U ∪ Z))

variable {L₀ : ℕ}
    (setup : Phase.Settings N R G ε v H₀)
    (pr : Phase.Progress M W U V₀ o a c rank γ id v N R G ε H₀ s₀ thin sum bill)
    (seed : Admissible rank o a (W \ U) id γ v s₀.1.1 s₀.1.2)
    (size₀ : Cargo.mass u₁.c ≤ N)
    (size₂ : Cargo.mass u₂.c ≤ N)
    (bp : u₂.p ≤ N*L₀) (bq : u₂.q ≤ R*L₀)
local notation "env₀" => ((v,u₁.c),u₁.d,rep)
local notation "env" => (env₀,s₀,R,G)
local notation "rec" => Turn.receipt tT
local notation "bill₀" => Turn.full N ε tT
local notation "post" => Prod.snd (Prod.snd (Prod.fst (rec)))

omit d pre in
theorem confirmed_eq : confirmed env₀ = u₂.c := w.rollback
omit d pre in
theorem dispatch_eq : dispatch env₀ (rec) = io := by
  unfold dispatch
  dsimp only
  rw [w.current,confirmed_eq w] <;> rfl

omit pre in
include setup pr size₀ size₂ in
theorem supply :
    (kT).2.1+1 ≤ factor N L₀ * bill₀ ∧
    price io+1 ≤ factor N L₀ * bill₀ ∧
    129 * bill₀ ≤ factor N L₀ * bill₀ ∧
    Carrier.markup L₀ (TF.scale N) * (2 * bill₀) ≤ factor N L₀ * bill₀ := by
  have u := Turn.extra w.hit.claim d pr (issued w pr.cur.toRecord)
  dsimp only at u
  have q : N ≤ 2*bill₀ := by
    apply le_trans _ u
    have x : N ≤ N*(width s₀.1.2 + (changes a b).card*2+2+1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    exact (x.trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
  have y : (Turn.fromTicket kT).1 ≤ 2*total v := by
    rw [(issued w pr.cur.toRecord).list.2]
    exact (logical w d pr.cur).trans ((logical_small w d pr.cur).trans (Nat.mul_le_mul_left _ pr.cur.size))
  have x := setup.room
  rw [extent w]
  change _ ∧ 2*total v + (Turn.fromTicket kT).1 + Cargo.mass u₂.c + 1 ≤ _ ∧ _
  rw [factor,add_mul,mul_comm 2 (Carrier.markup ..),mul_assoc (Carrier.markup ..)]
  omega

end NR15.Root.Board.Gallery
