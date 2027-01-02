import NR15.Flag.VesselUpdate
import NR15.Flag.VesselHere
import NR15.Flag.VesselPalePrint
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

variable {x₀ : Task F} {v₀ : State F} {u : Gift F}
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

variable {D : Station.Stroke F N} {W₀ W₁ : Chamber.Cell F N m}
    {Ψ : ℕ → Dual F (Fin N → F)} {page : Page F}
open Ridge NR53.Skew.Hubs NR53.Wedge

variable {w : Cassette.History F} {Z₁ : TagTree.Array}
    {T₀ : ℕ → Station.Node F N} {D₀ : ℕ → Station.Stroke F N}
    {Y : Station.Node F N}

variable {X₀ : Mem (Chamber.Cell F N m)}
    {r₁' : Profile a x job f}
    {w₁ : Cassette.History F}
    {tag : TagTree.Array}

variable {B' : Mem (Mix.Reg F N)} {shelf : Ramp.Rack.ListAt}

variable {cut : ℕ} {seed : Chamber.Cell F N m}
    {L₂ : Grid F}

variable (v : Position C A r₁' pay s V ξ code t₀ pick E Ψ q B'
      cut z₀ Z L₂ seed J l n T₀ D₀ X₀ H B L₀ w₀)
    (ahead : Ahead p q code.1 t₀ cut n)
    (piece : Printed C A r₁' pay s V ξ code t₀ pick E Ψ q₀ d W₀ W₁ D B n J l (D₀ (n-1)) (B' n) u)
    (prior : Chamber.face (X₀ n) = Chamber.face W₀)
    (small : (X₀ n).limit ≤ W₀.limit)
    (ρ : Ramp.Rota p q code.1 s ξ pick Q shelf B')
    (means : Chamber.Means δ p code.1 R h S L J l)
    (off : Outside p q₀ d ξ W₁ L₀ u.1.2)
    (retain : ∀ i < n, note u.2 i = note w₀.2 i)
    {w₂ : Cassette.Record F}

local notation "end₀" => (Ramp.refill p q (Prod.fst code) t₀ (n+1) E W₁)
local notation "A₁" => (store T₀ (n+1) end₀)
local notation "D₁" => (store D₀ n D)
local notation "X₁" => (store X₀ (n+1) W₁)
local notation "publish₀" => (Chamber.card ((a,(Fin.val q₀)),(Chamber.Cell.packet W₁)))
local notation "H₁" => (store H (Fin.val q₀) publish₀)
local notation "tag₁" => (Prod.fst (Prod.snd (Prod.fst (Prod.fst u))))
local notation "G₁" => (Prod.snd (Prod.fst u))

local notation "chart₀" => ((Ridge.index x,σ,τ,code) : Sail.Chart F)
local notation "agenda₀" => ((chart₀,a,z₀,ξ,Level.count x) : Sail.Agenda F)
local notation "survey₀" => ((agenda₀,Sail.plan (Ridge.index x,q.val)) : Sail.Survey F)

local notation "header₀" => (head survey₀ (lists x a) (S*h) l)

local notation "job₀" => ((header₀,live H B L₀ (X₀ n),w₀) : State F)
local notation "run₀" => (((n,1,G),job₀) : Task F)
local notation "fee₀" => (Chamber.due δ (Prod.fst code) R h S L p q₀)
local notation "rate₀" => (Ramp.cash δ (Prod.fst code) R h S L p q (Ramp.law D₁) n 1)
local notation "new₀" => (save (run₀,u))
local notation "uid₀" => (fun i : Fin N => ξ i.val)
local notation "list₀" => (Sail.listing survey₀)

open NR53.Wedge
variable {clock₀ : ℕ} {alt : Alt A}
    (age : Clock p t₀ clock₀)
    (walk : Tide x A job f pay s V alt E 0)
    (cal : Begins x A job f pay s V 0) (inc : Growing N x 0) (dye : Paint x s)
    (real : Torch.Actual p E Ψ)
    (white₀ : Beat p q q₀ true n)
    (leaves : Identifies a Z m)
    (bound : m ≤ cut)
local notation "inv₀" =>
  (Inv C A r₁' pay s V ξ code t₀ pick E Ψ q B' cut z₀ Z L₂ seed J l header₀)
local notation "form₀" => (Wedge.Form.val (matrixForm alt))
local notation "fringe₀" => (Flood.fringeRows x p q₀ s E ξ)
local notation "input₀" => (Moor.Active form₀ (B' n) (Moor.current s uid₀ T₀ n) G)

include stamp focus v ahead ρ means age walk cal inc dye real white₀ leaves bound
theorem white_step (index : B' n = fringe₀) (active : input₀) :
  (∃ T₁ D₂ x₁ z, inv₀ (n+1) T₁ D₂ x₁ ∧
    Ramp.Preserve n T₀ T₁ D₀ D₂ (view job₀).2.1 (view x₁).2.1 ∧
    act C δ run₀ x₁ z ∧ 1 ≤ z ∧
    ∀ j, z ≤ Ramp.price δ (Prod.fst code) R h S L p q (Ramp.law D₂) j n 1) := by
  obtain ⟨a₁,x₁⟩ := pale_status v white₀
  have h₁ : m ≤ (X₀ n).limit := by
    apply bound.trans
    exact (ahead n le_rfl q₀ true white₀).trans (le_trans
      (by unfold Zone.openAt Zone.start Zone.mark;omega) a₁.lower)
  have valid : ∀ i < m, TagTree.Valid B (X₀ n).limit i {i} 2 :=
    fun i h => TagTree.Valid.leaf ((v.former i (h.trans_le bound)).trans (leaves i h))
      (h.trans_le h₁)
  have f : Mix.Covers form₀ (B' n) (Chamber.content x E s uid₀ (X₀ n)) G :=
    Mix.Covers.cut active le_rfl ((current v).trans le_sup_left)
  have r := v.trial n le_rfl _ _ white₀
  rw [index] at f r
  obtain ⟨W₂,D₂,u₁,b,c⟩ := pale_print (z₀:=z₀) (H:=H) (w₀:=w₀) r₁' stamp focus
    walk cal inc dye real means ρ.key a₁ white₀ valid C f r
  have c₁ : Printed C A r₁' pay s V ξ code t₀ pick E Ψ q₀ true
      (X₀ n) W₂ D₂ B n J l (D₀ (n-1)) (B' n) u₁ := by rw [index];exact c
  exact ⟨_,_,_,_, update white₀ v ahead c₁ rfl le_rfl ρ means x₁ dye age b⟩

end NR15.Flag.Aux.Vessel
