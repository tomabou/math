import NR15.Flag.VesselLists
import NR15.Flag.RampRim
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

def head (u : Sail.Survey F) (y : Lists F) (h l : ℕ) : Header F :=
  ((u,y),Sail.listing u,h,l)

def resulting (u : Fold.Panel F) (q : ℕ) (d : Bool) :=
  if d then Fold.body (Fold.Panel.lists u q) else Fold.core (Fold.Panel.lists u q)

local notation "header₀" => (head survey₀ (lists x a) (S*h) l)
local notation "read₀" => (((n,1,G),header₀,st,w₀) : Task F)
local notation "before₀" => ((H,B,L₀,Δ,j₀,r₁) : Status F)
local notation "pack₀" => (((n,1,G),header₀,before₀,w₀) : Task F)
local notation "aim₀" => (Sail.heading code p t₀ pick q₀)
local notation "ship₀" => (Sail.sailing a H aim₀ q₀)
local notation "layout₀" => (Torch.pairs a q₀)

include g

theorem mark_eq : mark read₀ = (q₀.val,d) := (Sail.locate g).2

theorem name_eq : name read₀ = q₀.val :=
  congrArg Prod.fst (mark_eq g)

theorem pale_eq : pale read₀ = d := congrArg Prod.snd (mark_eq g)

theorem place_eq : place read₀ = (a,q₀.val) :=
  Prod.ext rfl (name_eq g)

theorem ids_eq : postIds read₀ = resulting a q₀.val d := by
  rw [postIds,pale_eq g,place_eq g];rfl

theorem audience_eq :
    audience read₀ = (Torch.audience q₀ false,Torch.audience q₀ true) := by
  rw [audience,name_eq g]
  exact queues_at q₀

include r₀ in
theorem line_eq :
    sectionAt read₀ = (Torch.paper a q₀ layout₀ false,Torch.paper a q₀ layout₀ true) := by
  rw [sectionAt,name_eq g]
  exact Torch.issued r₀

include stamp focus in
theorem boat_eq : boat pack₀ = ship₀ := by
  rw [boat,place_eq g,name_eq g]
  exact Sail.ship_at stamp focus p q₀ _ _

theorem row_eq (e : Bool) :
    row pack₀ e = L₀ (Torch.code q₀.val e) := by rw [row,name_eq g];rfl

end NR15.Flag.Aux.Vessel
