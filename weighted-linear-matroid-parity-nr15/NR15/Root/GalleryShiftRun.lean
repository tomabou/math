import NR15.Root.GalleryBelt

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

omit pre d w
include size₀ size₂ setup
theorem run_shift :
    let kT := assign ((v,u₁.c),u₁.d,rep)
    let tT := Turn.ticket R G v s₀ kT
    let yT := Turn.newValue v s₀ kT
    let B₀ := keepAt u₁ (Prod.snd (Prod.fst (Prod.snd rep)))
    let io := ((v,B₀,Cargo.book u₁.c),(yT,Turn.fromTicket kT),u₂.c)
    let fresh := steer (engine io)
    let env₀ := ((v,u₁.c),u₁.d,rep)
    let env := (env₀,s₀,R,G)
    let receipt₀ := Turn.receipt tT
    let post := Prod.snd (Prod.snd (Prod.fst (receipt₀)))
    let ss := Haul.posed kit (Cargo.panel u₄.c) (chamber v s₀) cache u₁.c u₁.d (p₃+p₀) (q₃+q₀)
    let asked := Haul.command kit (Cargo.panel u₄.c) (chamber v s₀) cache u₁.c u₁.d (p₃+p₀) (q₃+q₀)
    let unit := (env,ss)
    let edition := (receipt₀,z',activate io)
    let frame := (unit,edition)
    let Dpost := Carrier.overlay (capacity v) (Cargo.mass u₂.c) (post).1.2 z'
    let movement := Gate.Track.transfer k₁ ε (Gate.Track.delta asked rep fresh Dpost (Display.change (engine io)) (receipt₀).2.2.1)
    let movementCost := (⌈T₀⌉₊ + (2*N + 1))
    movement (mask,cache₁) T₀ →
    (shift F k₁ setup.bound.slack).Runs frame (mask,cache₁) movementCost := by
  intro kT tT yT B₀ io fresh env₀ env receipt₀ post ss asked unit edition frame Dpost movement movementCost a
  have x : capacity v ≤ N := setup.room
  have p : 0 < movementCost := (Nat.succ_pos _).trans_le (Nat.le_add_left ..)
  have y : T₀ ≤ ((movementCost:ℕ):ℝ) :=
    (Nat.le_ceil T₀).trans (Nat.cast_le.mpr (Nat.le_add_right ..))
  refine ⟨(frame,asked),⟨rfl,Haul.run_issue ?_⟩,
    ((frame,asked),Dpost),⟨rfl,rfl,?_⟩,relay ((frame,asked),Dpost),
    ⟨rfl,p⟩,T₀,a,y,p⟩
  · change capacity v + Cargo.mass u₁.c + 1 ≤ _
    exact (Nat.succ_le_succ ((Nat.add_le_add x size₀).trans_eq (two_mul _).symm)).trans (Nat.le_add_left ..)
  change capacity v + Cargo.mass u₂.c + 1 ≤ _
  exact (Nat.succ_le_succ ((Nat.add_le_add x size₂).trans_eq (two_mul _).symm)).trans (Nat.le_add_left ..)

omit size₀
include w
theorem run_prepare :
    let kT := assign ((v,u₁.c),u₁.d,rep)
    let tT := Turn.ticket R G v s₀ kT
    let yT := Turn.newValue v s₀ kT
    let B₀ := keepAt u₁ (Prod.snd (Prod.fst (Prod.snd rep)))
    let io := ((v,B₀,Cargo.book u₁.c),(yT,Turn.fromTicket kT),u₂.c)
    let fresh := steer (engine io)
    let env₀ := ((v,u₁.c),u₁.d,rep)
    let env := (env₀,s₀,R,G)
    let receipt₀ := Turn.receipt tT
    let post := Prod.snd (Prod.snd (Prod.fst (receipt₀)))
    let postDesk := chamber v post
    let lamp := Prod.fst (lamps v yT)
    let line := ((mapTo v (Prod.fst (Prod.fst s₀)),lamp),Cargo.book u₁.c, Prod.snd (Prod.snd (Prod.snd receipt₀)))
    let deck := (postDesk,line)
    let litB := Gate.keep fresh mask
    let sheet := Display.record (engine io)
    let newCanvas := Cargo.draw litB sheet z' (Pile.rebuild litB sheet) (Cargo.tick u₂.c) (Cargo.cap u₂.c)
    let queryIn := ((deck,Turn.fromTicket kT),newCanvas)
    let ss := Haul.posed kit (Cargo.panel u₄.c) (chamber v s₀) cache u₁.c u₁.d (p₃+p₀) (q₃+q₀)
    let unit := (env,ss)
    let edition := (receipt₀,z',activate io)
    let frame := (unit,edition)
    let after := (frame,(mask,cache₁))
    (prepare F).Runs after ((post,newCanvas,cache₁),queryIn) (N+1) := by
  intro kT tT yT B₀ io fresh env₀ env receipt₀ post postDesk lamp line deck litB sheet newCanvas queryIn ss unit edition frame after
  let y := Pile.rebuild litB sheet
  have a : 2*total v+1 ≤ N+1 := le_trans setup.room (Nat.le_succ _)
  refine ⟨(after,y),⟨rfl,rfl,Nat.succ_le_succ size₂⟩,
    ((after,y),postDesk),⟨rfl,rfl,a⟩,(((after,y),postDesk),lamps v yT),⟨rfl,rfl,a⟩,
    ?_,Nat.succ_pos _⟩
  change _ = outline (after,y) ((deck,Turn.fromTicket kT),canvas after y)
  unfold outline canvas
  dsimp only
  rw [confirmed_eq w]
  rfl


end NR15.Root.Board.Gallery
