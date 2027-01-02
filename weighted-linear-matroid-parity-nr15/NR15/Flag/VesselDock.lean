import NR15.Flag.VesselLand
import NR15.Flag.ChamberContent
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

variable {r₁' : Card}
    {W₂ : Chamber.Cell F N m}
    {a₀ b₀ : Fin N}
    {i₀ : Mem ℕ}

variable (v₁ : Docked x V s n a₀ r₁' Z i j W₀ E Y₀ Q (Bundle.name r₁'.1))

theorem tint_of_wanted {d : Ledger F N (Fin m)} {p : Bundle.Packet}
    (s : Bundle.Stores d p)
    {b : Bool} {i : Fin d.n} (y : Bundle.wanted p b i.val) :
    b = false ∨ d.tint i = 1 := by
  rcases y with y|y
  · exact .inl y
  right
  rw [s.color,TF.tone,y];rfl

include v₁ in
theorem Docked.supplies (c : Bool) (i₁ : ℕ)
    (e : i₁ ∈ Bundle.pool r₁'.1 c) : ∃ w, Q c i₁ w := by
  obtain ⟨θ,t⟩ := v₁.card
  obtain ⟨a,h,f,rfl⟩ := Bundle.mem_pool.mp e
  let b : Fin W₀.data.n := ⟨a,h.trans_eq t.stores.len⟩
  exact ⟨_,v₁.arms b c (tint_of_wanted t.stores.toStores f)⟩

variable (cof : Coffer p K t₀ s ξ E V Ψ q₀ d W₀ D B L₀)
    (cal : Begins x A job f pay s V 0) (inc : Growing N x 0) (dye : Paint x s)
local notation "book₀" => (Chamber.card ((a,(Fin.val q₀)),(Chamber.Cell.packet W₀)))
local notation "uid₀" => (fun i : Fin N => ξ i.val)

include r₀ cof cal inc dye in
theorem docked (last : d = late q₀)
    (rows : ∀ j ∈ Fold.Body p q₀, W₀.row E j = Y₀ j)
    (arms : ∀ c i v, Chamber.content x E s uid₀ W₀ c i v →
       i ∈ Crossing.support W₀.packet false → Q c i v) :
    Docked x V s (Fold.top q₀) (Fold.hub p q₀) book₀
      B (Zone.endAt K (address K p t₀ q₀)) (Bottom.limit p q₀) W₀
      E Y₀ Q (Bundle.name W₀.packet) := by
  have h := landing r₀ cof cal inc dye last
  refine ⟨h,?_,?_⟩
  · intro j v
    rw [← h.lev]
    exact rows j (Fold.in_body.mpr v)
  intro j c v
  rw [← h.lev]
  exact arms _ _ _ (Chamber.arm cof.ready v) (Bundle.mem_pool.mpr
    ⟨_,j.isLt.trans_eq cof.ready.stores.len.symm,.inl rfl,rfl⟩)

end NR15.Flag.Aux.Vessel
