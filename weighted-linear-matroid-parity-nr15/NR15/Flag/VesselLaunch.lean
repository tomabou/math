import NR15.Flag.VesselAt
import NR15.Flag.VesselAct
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Vessel
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m n t i j k l h r o L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x}
    {q q₀ q₁ : Fold.Slot x}
    {s : Fin N → ℤ} {ξ : Mem ℕ} {E : Pullback F N}
    {d : Bool} {ι : Type} {T : ι → ℝ}
    {δ : ℝ} {C : Relay.Solver F}
open Station.Menu

variable {x₀ : Task F} {v₀ : State F} {u : Gift F} {w : Parcel F}
    {y z : ℝ}

variable {a : Fold.Panel F} {z₀ : Mem Card} {σ τ : Mem ℕ}
    {t₀ : Fold.Slot x → ℕ} {pick : Fold.Slot x → Fin N}
    {code : Epoch.Codes} {P Q : Mix.Reg F N}
    {Y₀ : Fin N → Fin N → F} {b : ℕ} {G L₀ : Grid F}
    {st : Status F} {w₀ : Cassette.Record F}
    {B : TagTree.Array} {H : Mem Card}
    {Δ : ℤ} {j₀ : ℕ} {r₁ : Bundle.Packet}
open NR53.Phys.Drain NR53.Skew NR53.Wedge.Recover
variable {U : Type} {job : Reprice.Task U N} {f : Fin m → U} {pay : Fin m → ℤ}
    {A : Matrix (Fin N) (Fin N) F} {V : Publication F N (Fin m)}
    {Z : TagTree.Array} {W : Fold.Slot x → ℕ}
    (r₀ : Profile a x job f)
    (stamp : ∀ q : Fold.Slot x, σ q.val = t₀ q)
    (focus : ∀ q : Fold.Slot x, τ q.val = (pick q).val)
    (g : Ridge.Beat p q q₀ d n)
open Ordered.Pale
local notation "chart₀" => ((Ridge.index x,σ,τ,code) : Sail.Chart F)
local notation "agenda₀" => ((chart₀,a,z₀,ξ,Level.count x) : Sail.Agenda F)
local notation "survey₀" => ((agenda₀,Sail.plan (Ridge.index x,q.val)) : Sail.Survey F)

local notation "header₀" => (head survey₀ (lists x a) (S*h) l)
local notation "read₀" => (((n,1,G),header₀,st,w₀) : Task F)
local notation "before₀" => ((H,B,L₀,Δ,j₀,r₁) : Status F)
local notation "pack₀" => (((n,1,G),header₀,before₀,w₀) : Task F)
local notation "aim₀" => (Sail.heading code p t₀ pick q₀)
local notation "ship₀" => (Sail.sailing a H aim₀ q₀)
local notation "layout₀" => (Torch.pairs a q₀)

local notation "left₀" => (Torch.paper a q₀ layout₀ false)
local notation "right₀" => (Torch.paper a q₀ layout₀ true)
local notation "row₀" => (L₀ (Torch.code (Fin.val q₀) false))
local notation "row₁" => (L₀ (Torch.code (Fin.val q₀) true))
local notation "job₀" => (((ship₀,left₀,G,row₀,B),ξ,Δ) : Hearth.Job F)
local notation "req₀" =>
  (((job₀,Torch.audience q₀ false,S*h,l),L₀) : Hearth.Demand F)
local notation "ticket₀" => ((Slip.clear a,(Fin.val q₀),layout₀) : Slip.Ticket F)
local notation "pin₀" => (Zone.mark (Prod.fst code) (Ridge.address (Prod.fst code) p t₀ q₀)+1)
local notation "ask₀" =>
  (((ticket₀,(r₁,pin₀),(fun _ _ => 0),j₀,B),ξ,G,row₁) : Brine.Request F)
local notation "order₀" => ((ask₀,right₀,Δ) : Brine.Order F)
local notation "bid₀" => (((order₀,Torch.audience q₀ true,S*h,l),L₀) : Hearth.Bid F)

include r₀ stamp focus

include g in
theorem demand_eq : demand pack₀ = req₀ := by
  simp only [demand,boat_eq stamp focus g,line_eq r₀ g,row_eq g,audience_eq g]
  rfl

include g in
theorem bid_eq : bid pack₀ = bid₀ := by
  simp only [bid,boat_eq stamp focus g,line_eq r₀ g,row_eq g,audience_eq g]
  rfl

theorem dark (u : Ridge.Beat p q q₀ false n) {v : Hearth.Seal F × Copper.Reply F}
    (b₁ : 1 ≤ y) (c : y ≤ z)
    (e : Cassette.issued C δ req₀ v y) :
    launch C δ pack₀ (black pack₀ v) z := by
  rw [launch,pale_eq u,ite_eq_right (by decide)]
  exact ⟨v,y,b₁,c,by rw [demand_eq r₀ stamp focus u];exact e,rfl⟩

theorem light (C : Relay.Solver F) (u : Ridge.Beat p q q₀ true n)
    (b₁ : 1 ≤ y) (c : y ≤ z)
    (e : Hearth.spent δ bid₀ y) :
    launch C δ pack₀ (white pack₀ (Hearth.endWhite bid₀)) z := by
  rw [launch,pale_eq u,ite_eq_left rfl,accepts,bid_eq r₀ stamp focus u]
  exact ⟨y,b₁,c,e,rfl⟩

end NR15.Flag.Aux.Vessel
