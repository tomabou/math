import NR15.Root.GalleryPurchase
import NR15.Root.TendJoin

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

include nc entry
theorem palette :
    Tend.Palette ι u₂.S toS h toH (mapTo v s₀.1.1) (postDesk).2.2.1 lamp ∧
    Vault.Paint ι shade u₂.S (postDesk).2.1 := by
  have a₀ := w.hit.claim.realm.slice subset_union_left w.hit.claim.file.yard.all
  have y := office (s₀:=s₀) pre a₀
  have z : u₂.S ⊆ world rank o a (W \ U) := realm_world a₀
  exact ⟨⟨y.bij.mono (fun _ t => z t),
    (force w d pre nc).faithful,y.names,entry.office.names,
    fun _ g => (updated w d pre).test_lamp g a₀⟩,fun _ g => y.color _ (z g)⟩

omit nc in
theorem stock : toS ⊆ Board.stock rank o a (W \ U) := by
  exact (show toS ⊆ world₁ from realm_world (active_realm ..)).trans
    (world_sub.trans (stock_mono pre.first d.rise
      (sdiff_subset_sdiff (Subset.refl _) subset_union_left)))

include p'
theorem bundle (δ : 0 < ε) :
    ∃ jv Y₁, moved jv ∧ Hall.Casts afterK toH slots (Hall.reserve toH toS u₂.e)
      (fun i => beforeK *ᵥ jv i) Y₁ ∧
      Tend.Scripts δ ι h shade u₂.e u₂.V P Y₁ X₀ deck := by
  have f := force w d pre nc
  obtain ⟨jv,m⟩ := f.toTrial.move f.best
  have y := Turn.signal w.hit.claim d pre (issued w pre.toRecord) p' R G m
  exact ⟨jv,_,m,Tend.bundle entry (realm_world (active_realm ..)) f.toPassage m y
    (stock w d pre entry) pre.graded (palette w d pre nc entry).1 f.label f.active δ |>.choose_spec⟩

end NR15.Root.Board.Gallery
