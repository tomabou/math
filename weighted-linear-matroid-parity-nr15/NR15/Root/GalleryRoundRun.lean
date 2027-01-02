import NR15.Root.GalleryShiftRun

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

open Display

variable {z' : Carrier.Notes F} {D' : Port.Factors F} {mask : Mem Bool}
    (hz : z'.1 = (Cargo.notes u₂.c).1)
    (hd : Display.Printed (remaining M o b (U ∪ Z))
      (activeSet rank o b u₂.S ∪ namesOf Y ((W \ U) \ Z)) (slot v id) (color γ)
      (capacity v) (Cargo.mass u₂.c) z' D')
    (p' : Phase.Period M W U V₀ o a c rank γ id v s₀)

open Hall
variable {J' : Finset ℕ}

variable {L₀ : ℕ}
    (setup : Phase.Settings N R G ε v H₀)
    (pr : Phase.Progress M W U V₀ o a c rank γ id v N R G ε H₀ s₀ thin sum bill)
    (seed : Admissible rank o a (W \ U) id γ v s₀.1.1 s₀.1.2)
    (size₀ : Cargo.mass u₁.c ≤ N)
    (size₂ : Cargo.mass u₂.c ≤ N)
    (bp : u₂.p ≤ N*L₀) (bq : u₂.q ≤ R*L₀)

variable {jv : ℕ → Axis I Y → F} {Y₁ : ℕ → Finset (Axis I Y)}
    (entry : Prepared M W (U ∪ Z) o b rank γ id v (Turn.receipt
      (Turn.ticket R G v s₀ (assign ((v,u₁.c),u₁.d,rep)))).1.2.2
      (activeOwner rank o b u₂.S) (activeSet rank o b u₂.S) N R ε X₀)

variable {J₁ : Job F (TF.Request F) (Loom.Package F)}
    (sound : TF.Sound F J₁)

variable {L₁ p₃ q₃ : ℕ} {cache₁ : Gate.Track.Cache F} {T₀ : ℝ}
    {u₄ u₅ : Place (Axis I Y) F}

omit pre d
include size₀ size₂ setup

theorem run_next :
    let kT := assign ((v,u₁.c),u₁.d,rep)
    let tT := Turn.ticket R G v s₀ kT
    let yT := Turn.newValue v s₀ kT
    let B₀ := keepAt u₁ (Prod.snd (Prod.fst (Prod.snd rep)))
    let shade := color γ
    let io := ((v,B₀,Cargo.book u₁.c),(yT,Turn.fromTicket kT),u₂.c)
    let fresh := steer (engine io)
    let env₀ := ((v,u₁.c),u₁.d,rep)
    let env := (env₀,s₀,R,G)
    let receipt₀ := Turn.receipt tT
    let bill₀ := Turn.full N ε tT
    let post := Prod.snd (Prod.snd (Prod.fst (receipt₀)))
    let postDesk := chamber v post
    let slots := Hall.change P u₂.V u₂.e
    let lamp := Prod.fst (lamps v yT)
    let line := ((mapTo v (Prod.fst (Prod.fst s₀)),lamp),Cargo.book u₁.c, Prod.snd (Prod.snd (Prod.snd receipt₀)))
    let deck := (postDesk,line)
    let litB := Gate.keep fresh mask
    let sheet := Display.record (engine io)
    let newCanvas := Cargo.draw litB sheet z' (Pile.rebuild litB sheet) (Cargo.tick u₂.c) (Cargo.cap u₂.c)
    let costP := ∑ z ∈ slots, Decay.arm u₂.e z
    let costQ := ∑ z ∈ slots, Decay.hubs h shade u₂.e z
    let tariff := Cargo.tariff (capacity v) X₀ (costP) (costQ)
    let queryIn := ((deck,Turn.fromTicket kT),newCanvas)
    let ticketCost := (P.card + 1 + tariff)
    let ss := Haul.posed kit (Cargo.panel u₄.c) (chamber v s₀) cache u₁.c u₁.d (p₃+p₀) (q₃+q₀)
    let asked := Haul.command kit (Cargo.panel u₄.c) (chamber v s₀) cache u₁.c u₁.d (p₃+p₀) (q₃+q₀)
    let unit := (env,ss)
    let edition := (receipt₀,z',activate io)
    let Dpost := Carrier.overlay (capacity v) (Cargo.mass u₂.c) (post).1.2 z'
    let movement := Gate.Track.transfer k₁ ε (Gate.Track.delta asked rep fresh Dpost (Display.change (engine io)) (receipt₀).2.2.1)
    let movementCost := (⌈T₀⌉₊ + (2*N + 1))
    let fullRound := factor N L₀ * bill₀ + movementCost + ticketCost
    (job F setup.bound.slack).Runs env edition (factor N L₀ * bill₀) →
    movement (mask,cache₁) T₀ →
    (Tend.supply setup.bound.slack J₁).Runs queryIn (u₅.c,costP,costQ) ticketCost →
    (Gallery.next setup.bound.slack k₁ J₁).Runs unit
      (post,(newCanvas,cache₁),u₅.c,costP,costQ) fullRound := by
  intro kT tT yT B₀ shade io fresh env₀ env receipt₀ bill₀ post postDesk slots lamp line deck litB sheet newCanvas costP costQ tariff queryIn ticketCost ss asked unit edition Dpost movement movementCost fullRound prod a c
  let frame := (unit,edition)
  let after := (frame,(mask,cache₁))
  have z : N+1 ≤ movementCost :=
    (Nat.succ_le_succ (Nat.le_mul_of_pos_left N (by decide : 0 < 2))).trans (Nat.le_add_left ..)
  have y : movementCost ≤ fullRound := (Nat.le_add_left ..).trans (Nat.le_add_right ..)
  have t := run_shift setup size₀ size₂ a
  have p := run_prepare (R:=R) (G:=G) (mask:=mask) (cache₁:=cache₁) (u₄:=u₄)
    (cache:=cache) (p₃:=p₃) (q₃:=q₃) (z':=z') w setup size₂
  let values := ((post,newCanvas,cache₁),queryIn)
  exact ⟨frame,⟨rfl,(job F setup.bound.slack).mono prod
      ((Nat.le_add_right ..).trans (Nat.le_add_right ..))⟩,after,
    ⟨rfl,(shift F k₁ setup.bound.slack).mono t y⟩,
    values,(prepare F).mono p (z.trans y),(values,u₅.c,costP,costQ),
    ⟨rfl,(Tend.supply setup.bound.slack J₁).mono c (Nat.le_add_left ..)⟩,
    rfl,(Nat.succ_pos _).trans_le (z.trans y)⟩


end NR15.Root.Board.Gallery
