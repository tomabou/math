import NR15.Flag.VesselJournal
import NR15.Flag.VesselSilent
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
    {e : Fin N → F} {d₁ : Bool}
    (ρ : Ramp.Rota p q K s ξ pick Q shelf B')
    (means : Chamber.Means δ p K R h S L J l)
    (ok : Chamber.Done s (fun i => ξ i.val) E V job f p q₀ K J l W₀ W₁
      D page B k Ψ d u.1)

def Future (p : Level.Sound N x) (q : Fold.Slot x) (n : ℕ)
    (Ψ : ℕ → Dual F (Fin N → F)) (B' : Mem (Mix.Reg F N)) (L : Grid F) :=
  ∀ i, n ≤ i → ∀ r d, Beat p q r d i → ∀ j v, B' i false j v →
    Torch.Hears p Ψ r d L j v

def Outside (p : Level.Sound N x) (q₀ : Fold.Slot x) (d : Bool) (ξ : Mem ℕ)
    (b : Chamber.Cell F N m) (L L' : Grid F) :=
  ∀ i, (∀ j ∈ finalArea p q₀ d, ξ j.val ≠ i) →
    i ∉ Crossing.support b.packet false → ∀ j, L' j i = L j i

include ρ means g in
theorem advance_trial (old : Future p q n Ψ B' L₀)
    (live : Crossing.support W₁.packet false ⊆ Zone.arms K (rank p q₀))
    (limit : Outside p q₀ d ξ W₁ L₀ G) : Future p q (n+1) Ψ B' G := by
  intro i h r c v j e f a b l
  have m := ρ.fresh v.bound f h
  rw [g.finalArea ρ.linked] at m
  have y : j ∉ Crossing.support W₁.packet false := by
    rw [← g.sub.2.1] at live
    exact fun t => ρ.avoids means v.bound f (live t)
  exact (limit j m y _).trans (old i (Nat.le_of_succ_le h) r c v j e f a b l)

local notation "chart₀" => ((Ridge.index x,σ,τ,code) : Sail.Chart F)
local notation "agenda₀" => ((chart₀,a,z₀,ξ,Level.count x) : Sail.Agenda F)
local notation "survey₀" => ((agenda₀,Sail.plan (Ridge.index x,q.val)) : Sail.Survey F)

local notation "header₀" => (head survey₀ (lists x a) (S*h) l)
local notation "read₀" => (((n,1,G),header₀,st,w₀) : Task F)
local notation "before₀" => ((H,B,L₀,Δ,j₀,r₁) : Status F)
local notation "pack₀" => (((n,1,G),header₀,before₀,w₀) : Task F)

include r₀ g ok in
theorem off_area (e : launch C δ read₀ u y) :
    Outside p q₀ d ξ W₁ (trials read₀) u.1.2 := by
  intro i m a
  exact saved_trial r₀ g e m (by rw [ok.writes]; exact a)

end NR15.Flag.Aux.Vessel
