import NR15.Flag.VesselHere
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


def startup (F : Type) [Field F] [DecidableEq F] (P : Bundle.Packet) : Cassette.Record F :=
  let v := Cassette.initial F
  ((v.1.1,v.1.2.1,Mix.armShelf P),v.2)

def resting (p : Fin N) (a : Station.Node F N) (i : ℕ) : Station.Stroke F N :=
  ⟨(Cassette.initial F).1.1.1 i,a.chart,p,fun _ => 0,
    fun _ => ∅,⊥,fun _ _ => False,fun _ _ _ _ _ _ => False,0⟩

local notation "new₁" => Ramp.refill (Profile.sound r₁') q (Prod.fst code) t₀ 0 E seed

theorem opening
    (ready : Station.Ready s new₁)
    (side : Crossing.support seed.packet false ⊆ Zone.arms code.1 (Ridge.rank r₁'.sound q))
    (cost : ∀ c, #(Bundle.pool seed.packet c) ≤ 2*Ridge.rows r₁'.sound q c)
    (trial : Future r₁'.sound q 0 Ψ B' L₂) :
    Position C A r₁' pay s V ξ code t₀ pick E Ψ q B' cut z₀ Z L₂ seed J l 0
      (fun _ => new₁) (resting seed.pivot new₁) (fun _ => seed) z₀ Z L₂
      (startup F seed.packet) := by
  refine ⟨rfl,(fun i h => by rw [Nat.eq_zero_of_le_zero h]),?_,unused,fun _ _ => rfl,fun i h => (Nat.not_lt_zero i h).elim,fun _ _ => rfl,trial,rfl,fun _ => ⟨rfl,rfl,rfl⟩,?_⟩
  · refine ⟨⟨⟨ready,side,Nat.zero_le _,cost,?_,?_⟩,?_,?_⟩,?_,?_⟩
    · intro i h;omega
    · intro i h;omega
    · intro i h;omega
    · exact Mix.archiveShelf_same (fun _ => seed.packet) 0
    · intro h;omega
    intro i h;omega
  intro h;omega

end NR15.Flag.Aux.Vessel

