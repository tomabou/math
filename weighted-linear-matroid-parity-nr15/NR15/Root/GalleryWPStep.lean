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

local notation "postDesk" => chamber v post
local notation "slots" => Hall.change P u₂.V u₂.e
local notation "lamp" => Prod.fst (lamps v yT)
local notation "line" => ((mapTo v (Prod.fst (Prod.fst s₀)),lamp),Cargo.book u₁.c,
    Prod.snd (Prod.snd (Prod.snd rec)))
local notation "deck" => (postDesk,line)
local notation "price" => priority I rank
variable {jv : ℕ → Axis I Y → F} {Y₁ : ℕ → Finset (Axis I Y)}
    (entry : Prepared M W (U ∪ Z) o b rank γ id v (Turn.receipt
      (Turn.ticket R G v s₀ (assign ((v,u₁.c),u₁.d,rep)))).1.2.2
      (activeOwner rank o b u₂.S) (activeSet rank o b u₂.S) N R ε X₀)
local notation "moved" => Hall.Moved beforeK points u₂.R u₂.V P u₂.e
local notation "casts" => Hall.Casts afterK toH slots (Hall.reserve toH toS u₂.e)
    (fun i => beforeK *ᵥ jv i) Y₁
local notation "scripts" => Tend.Scripts δ ι h shade u₂.e u₂.V P Y₁ X₀ deck

local notation "litB" => Gate.keep fresh mask
local notation "sheet" => Display.record (engine io)
local notation "newCanvas" => Cargo.draw litB sheet z' (Pile.rebuild litB sheet)
  (Cargo.tick u₂.c) (Cargo.cap u₂.c)
local notation "newScope" => Board.Scope afterK rank o b toH (W \ (U ∪ Z))
local notation "reserve" => Tend.Remaining afterK toH axis₁ toS units₁ cols₁ afterE slots
local notation "fired" => Hall.Fired afterK toH toS u₂.e P u₂.R u₂.V J'
local notation "costP" => ∑ z ∈ slots, Decay.arm u₂.e z
local notation "costQ" => ∑ z ∈ slots, Decay.hubs h shade u₂.e z
local notation "tariff" => Cargo.tariff (capacity v) X₀ (costP) (costQ)

local notation "budget" => ∃ p ≤ u₂.p, ∃ q ≤ u₂.q,
  Filed rank o b (W \ (U ∪ Z)) id γ v z' (post).1.2 N (Cargo.mass u₂.c) p q
local notation "now" => Current M W (U ∪ Z) o b rank γ id v post toH N

local notation "queryIn" => ((deck,Turn.fromTicket kT),newCanvas)
local notation "ticketCost" => (P.card + 1 + tariff)
local notation "charge" => Tend.Delivered h toH shade u₂.S u₂.V u₂.e (capacity v)
variable {J₁ : Job F (TF.Request F) (Loom.Package F)}
    (sound : TF.Sound F J₁)

variable {L₁ p₃ q₃ : ℕ} {cache₁ : Gate.Track.Cache F} {T₀ : ℝ}
    {u₄ u₅ : Place (Axis I Y) F}
local notation "ss" => Haul.posed kit (Cargo.panel u₄.c) (chamber v s₀) cache u₁.c u₁.d
    (p₃+p₀) (q₃+q₀)
local notation "asked" => Haul.command kit (Cargo.panel u₄.c) (chamber v s₀) cache u₁.c u₁.d
    (p₃+p₀) (q₃+q₀)
local notation "unit" => (env,ss)
local notation "edition" => (rec,z',activate io)
local notation "frame" => (unit,edition)
local notation "after" => (frame,(mask,cache₁))
local notation "Dpost" => Carrier.overlay (capacity v) (Cargo.mass u₂.c) (post).1.2 z'
local notation "movement" => Gate.Track.transfer k₁ ε
    (Gate.Track.delta asked rep fresh Dpost (Display.change (engine io)) (rec).2.2.1)
local notation "movementCost" => (⌈T₀⌉₊ + (2*N + 1))

variable {X₁ : ℕ}
    (base : Drive.Setup (remaining M o a U) h (priority I rank) (slot v id) (color γ)
      (namesOf Y (W \ U)) (world rank o a (W \ U)) N (valid rank o a (W \ U) id v)
      (chamber v s₀) u₄ u p₃ q₃ kit level ε X₁ R k₁)
    (running : Running kit level (Cargo.panel u₄.c) (consume v s₀ u₄.c) cache)
    (reply : Haul.Reply kit u₄ u₁ (chamber v s₀) (p₃+p₀) (q₃+q₀)
      (Pipe.plus u₂.g P) (k₀+1) rep m)
    (payable : 4*black v ≤ level.K)
local notation "lim" => (1 + 8*Haul.cost kit (p₃+p₀) (q₃+q₀))
local notation "surcharge" => Gate.Track.succeeding kit level prev Dpost
    (Pipe.plus u₂.g P) lim

include nc base hz hd p'
theorem shape :
    Gate.Fit (Gate.tall (plan kit)) (Gate.short (plan kit)) fresh ∧
      (Gate.Alight.blackSites fresh).card ≤ Gate.short (plan kit) := by
  have x := base.size w.head
  let c := Cargo.draw fresh sheet z' (Pile.rebuild fresh sheet) (Cargo.tick u₂.c) (Cargo.cap u₂.c)
  have e : Haul.Size (plan kit) c (Marks.blank c) :=
    ⟨x.short,(Nat.le_add_right _ _).trans x.sum,Nat.zero_le _,
      (discount w d pre nc hz hd p').trans x.black,x.height⟩
  exact e.board (layout w d pre nc).short

omit hd
include running reply payable
theorem advance_wp
    (tag : Display.Printed afterK toW ι shade (capacity v) (Cargo.mass u₂.c) z' Dpost)
    (t : Gate.Track.Tariff kit level Dpost k₁ ε) :
    ∃ out : Gate.Track.Answer F, ∃ T₀, movement out T₀ ∧
      Gate.Settled fresh Dpost out.1 ∧ Running kit level (Gate.keep fresh out.1) Dpost out.2 ∧
      T₀ + potential kit level (Gate.keep fresh out.1) Dpost out.2 ≤
        escrow kit level cache m + surcharge := by
  obtain ⟨g,x⟩ := shape w d pre nc hz tag p' base
  obtain ⟨out,T₀,r,y,c,s⟩ := running.success base.context t (base.frame w.march)
    (base.measure w.march) reply (transfer (R:=R) (G:=G) w d pre nc hz tag p')
    (switched w d pre nc) g x (fun _ => (actual_small w d pre).trans payable)
  rw [Haul.aim_meter] at s
  exact ⟨out,T₀,r,y,c,s⟩

end NR15.Root.Board.Gallery
