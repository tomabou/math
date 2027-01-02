import NR15.Flag.WarmHeavy
import NR15.Flag.PaleFinish
import NR15.Flag.PaleReplica
import NR15.Flag.VesselEquipped
import NR15.Flag.WarmParallel
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Vessel
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR53.Phys.Drain NR53.Skew NR53.Wedge.Recover
open NR53.Branched.Rescan.Period
open NR53.Skew.Hubs NR53.Wedge
open Station.Menu Ridge
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m n t i j k l h o L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x}
    {a : Fold.Panel F} {U : Type} {job : Reprice.Task U N} {f : Fin m → U}
    {q q₀ q₁ : Fold.Slot x}

variable {δ : ℝ} {C : Relay.Solver F} {A : Matrix (Fin N) (Fin N) F}
    {r : Profile a x job f} {pay : Fin m → ℤ}
    {s : Fin N → ℤ} {V : Publication F N (Fin m)}
    {ξ σ τ : Mem ℕ} {code : Epoch.Codes}
    {t₀ : Fold.Slot x → ℕ} {pick : Fold.Slot x → Fin N}
    {E : Pullback F N} {Ψ : ℕ → Dual F (Fin N → F)}
    {alt : Alt A} {clock₀ cut : ℕ}
    {Y₀ : Fin N → Fin N → F} {P Q : Mix.Reg F N}
    {z₀ : Mem Card} {Z : TagTree.Array} {G L₀ L₂ : Grid F} {M₀ : Mix.Shelf}
    {seed : Chamber.Cell F N m}

variable (env : Atlas δ C A r pay s V ξ σ τ code t₀ pick E Ψ alt R h S L J l clock₀)
    (ready₁ : Supply a p q V s E Ψ ξ Y₀ P Q code t₀ z₀ Z cut L₀)
    (first : Beat p q q₀ false 0)
    (skiff : Skiff a p q₀ s V E code t₀ pick z₀ Z Y₀ Q seed)
    (clear : Mix.Away P (Mix.armShelf seed.packet))
    (index₀ : Mix.Indexed M₀ P)
    (valid : Mix.consistent P)
    (old : Mix.Covers (Wedge.Form.val (matrixForm alt)) P P G)

local notation "aim₀" => (Sail.heading code p t₀ pick q₀)
local notation "dock₀" => (Wharf.beginAt aim₀)
local notation "uid₀" => (fun i : Fin N => ξ i.val)
local notation "first₀" => (Sail.sailing a z₀ aim₀ q₀)
local notation "chart₀" => ((Ridge.index x,σ,τ,code) : Sail.Chart F)
local notation "agenda₀" => ((chart₀,a,z₀,ξ,Level.count x) : Sail.Agenda F)
local notation "survey₀" => ((agenda₀,Sail.plan (Ridge.index x,q.val)) : Sail.Survey F)
local notation "header₀" => (head survey₀ (lists x a) (S*h) l)
local notation "crew₀" => (Sail.peers p q s E ξ Q Y₀ agenda₀ pick)
local notation "list₀" => (Sail.listing survey₀)

namespace Warm

def repeatAt (δ : ℝ) (P : Mem ℕ) : Row (Feed F) (State F) :=
  fun a => if pale a.1 then replicas δ P a else copies δ a

theorem line_low {x : Feed F} {u : State F} {t : ℝ}
    (r : copies δ x u t) : 1 ≤ t := r.choose_spec.2.1.1.1

theorem repeat_low {x : Feed F} {u : State F} {t : ℝ} {P : Mem ℕ}
    (r : repeatAt δ P x u t) : 1 ≤ t := by
  unfold repeatAt at r
  split at r
  · exact r.choose_spec.2.1.1.1
  exact line_low r

theorem paid_repeat (e : 0 < δ) :
    Bill F (fun a : Feed F × Mem ℕ => repeatAt δ a.2 a.1) := by
  have v : Bill F (fun a : Feed F × Mem ℕ => copies δ a.1) := by
    apply Bill.uniform
    intro I a b T r
    have t : Budget T := fun i => line_low (r i)
    exact (Fixed.var.fst.paid a t).seq ((paid_copies e).paid r)
  apply Bill.by_flag (fun a => pale a.1.1) (by circuit) (paid_replicas e) v
  intro a b t r
  exact ⟨repeat_low r,fun y => by simpa [repeatAt,y] using r,
    fun y => by simpa [repeatAt,y] using r⟩

end Warm

include env ready₁ in
theorem Atlas.subtable (g : Beat p q q₀ false n) :
    Subtable (crew₀ n) ξ Q Y₀ := by
  rw [heavy_register env.stamp env.focus g]
  exact Subtable.arrival ready₁.clean (env.means.injective env.keys) _

end NR15.Flag.Aux.Vessel

