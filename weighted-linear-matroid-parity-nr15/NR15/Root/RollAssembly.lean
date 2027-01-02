import NR15.Root.RollQuick

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Roll
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Booth NR15.Root.Loom NR15.DP NR53.Skew Matrix Module
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {v : ℕ → I → F} {f g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {K : Matrix I I F} {owner : I → I} {ρ : I → ℕ} {G : Finset I} {e : I → ℕ}
    {X D V R : Finset ℕ} {S T Q U : Finset I}
    {J J₁ J₂ : Net.Plan} {B : Block I F} {W : Stages I F} {Y : Sequence I F}

variable {w : Rack I F}

open DNS DNS.Spine
open NR15.Root.Index (Schema device)
variable {v₁ : Seed F} {f₁ : Mem F} {pre : Leads F} {C : Wires.Code F}
    {Δ : Mem F × Grid F} {j₀ k₀ : I}

def cut (x : Copy F × Body) (s : Size) : Schema := (s.1,s.2,x.2)
def rowSeat (x : Copy F × Body) (i : ℕ) : Index.Blank F :=
  (cut x (localSize x.1.1.2.1 i),(x.1.2 i).2)

def rowIdle (x : Copy F × Body) := (cut x (large x.1.1.2.1),(absent F).2)

theorem quick_seats :
    Quick F (scale (F:=F)) (fun x => seats x.1.1 x.1.2.1 x.2) := by
  have t := Index.tabQuick (show Fixed F (fun x : Copy F × Body => tally x.1) by circuit)
    (show Fixed F (rowIdle (F:=F)) by circuit)
    (show Fixed F (fun x : (Copy F × Body) × ℕ => rowSeat x.1 x.2) by circuit)
  exact quick_body.step (gather t (fun _ => Nat.le_add_right ..))

abbrev Ledger (F : Type) := (Body × Mem (Index.Blank F)) ×
  Mem ℕ × Stack × ℕ

def ledger (x : Copy F) : Ledger F :=
  ((body x,seats x.1.1 x.1.2.1 x.2),links x.1.1 x.2,heads x.1.1 x.2,
    fence x.1.1 x.2 (tally x))

theorem quick_ledger :
    Quick F (scale (F:=F)) ledger :=
  (quick_body.pair quick_seats).pair
    (gather (quick_links.pair (quick_heads.pair quick_fence)) (fun _ => Nat.le_add_right ..))

abbrev Lineup (F : Type) := Index.Crate F × Mem Bool × Schema

def lineup (x : (ℕ × Copy F) × Ledger F) : Lineup F :=
  let h := x.1.1
  let t := x.1.2
  let b := x.2
  let y := t.1.2.1
  let u := (t,b.1.1)
  (Index.shipment h (cut u (large y)) (b.2.2.2+1) (size t.1.1)
    b.2.1 (intervals y) b.2.2.1 b.1.2,b.1.1.2.2.2,cut u (small y))

def assembly (F : Type) [Field F] [DecidableEq F] : Job F (ℕ × Copy F) (Lineup F) :=
  ((Job.fast scale ledger quick_ledger).along Prod.snd (by circuit)).seq
    (Job.step lineup (by circuit))

variable (store₀ : Stored K owner e χ v₁) (token : ∀ i, f₁ (e i) = f i)
  (rd : Reading pre a b w.wire w.pegs w.vec e χ)
  (s : Framed w) (s₁ : Stars K owner) (p₀ : Painted w K f χ price b)

variable {z₀ : Strip} {y : Vista} (st : StripAt w z₀) (vs : VistaAt w K f y)
    (g₀ : Gauged w K f Δ)
local notation "box₀" => ((z₀,y,Δ) : Lens F)
local notation "paint" => color z₀
local notation "cell₀" => localSize y

variable (sent : ∀ j ∈ w.via, rank y j < (large y).2 → sentry y (rank y j) ≠ 0)
local notation "dim" => bodyLen z₀ y

local notation "pages" => make box₀
local notation "vf" => Rack.sheet w K f
local notation "ids" => Rack.X w K f
local notation "spare" => Rack.D w K f
local notation "visible" => Rack.named w K f


local notation "pos₀" => links z₀ pages
local notation "idle₀" => stamp z₀ pages
local notation "blue₀" => seats z₀ y pages
local notation "heads₀" => heads z₀ pages
local notation "sch" => schema z₀ y pages
local notation "σ" => schema z₀ y pages (large y)
local notation "τ" => schema z₀ y pages (small y)

include s st vs p₀ g₀ sent

def packaged (h : ℕ) (x : Lens F) : Lineup F :=
  let t := (x,make x)
  lineup ((h,t),ledger t)

local notation "order₀" => Index.shipment h σ (ceiling ids) (Sheet.free (vf))
  pos₀ (intervals y) heads₀ blue₀

theorem arranged : packaged h box₀ = (order₀,idle₀,τ) := by
  change (Index.shipment h σ (fence z₀ pages (size z₀)+1)
    (size z₀) pos₀ (intervals y) heads₀ blue₀,idle₀,τ) = _
  rw [end_at s p₀ st vs g₀ sent,size_eq st]
  rfl

omit s st vs p₀ g₀ sent in
theorem assemble_run (h : ℕ) (x : Lens F) :
    (assembly F).Runs (h,x,make x) (packaged h x) (scale (x,make x)+1) :=
  ⟨((h,x,make x),ledger (x,make x)),⟨rfl,rfl,le_rfl⟩,rfl,Nat.succ_pos _⟩

end NR15.Root.Roll
