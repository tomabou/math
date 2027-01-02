import NR15.Flag.VesselLand
import NR15.Flag.AliasCopy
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


variable {d₀ : Bool} {ξ₁ : Mem ℕ} {i₁ : Fin N} {e₁ : Fin N → F}
  {M₀ : Mix.Shelf} {u₁ : Fin N → ℕ}

def cargo (E : Pullback F N) (b : Chamber.Cell F N m) : Mix.Reg F N :=
  fun c i v => i ∈ Crossing.support b.packet c ∧
    Crossing.lookup b.packet (b.arm E) i = v

theorem checked : Mix.consistent (cargo E seed) := by
  rintro _ _ i _ _ ⟨_,rfl⟩ ⟨_,rfl⟩
  rfl

theorem listed : Mix.Records (Mix.armShelf seed.packet) (cargo E seed) := by
  intro c i
  rw [Mix.armShelf_mem]
  exact ⟨fun e => ⟨_,e,rfl⟩,fun ⟨_,e,_⟩ => e⟩

theorem arm_index : Mix.Indexed (Mix.armShelf seed.packet) (cargo E seed) :=
  listed.indexed checked

variable (live₁ : Chamber.Live x V s seed)
include live₁

theorem requested (w : cargo E seed d₀ i e₁) :
    ∃ j : Fin seed.data.n, seed.key j = i ∧
      (d₀ = false ∨ seed.data.tint j = 1) ∧ seed.arm E j = e₁ := by
  obtain ⟨m,u⟩ := w
  obtain ⟨l,t,y,rfl⟩ := Bundle.mem_pool.mp m
  let j : Fin seed.data.n := ⟨l,t.trans_eq live₁.stores.len⟩
  refine ⟨j,rfl,?_,(Crossing.lookup_at live₁.stores (seed.arm E) j).symm.trans u⟩
  rcases y with e|e
  · exact .inl e
  right
  rw [live₁.stores.color,TF.tone,show Bundle.black seed.packet j.val = true from e]
  rfl

theorem exposed {i : Fin seed.data.n}
    (w : d₀ = false ∨ seed.data.tint i = 1) :
    cargo E seed d₀ (seed.key i) (seed.arm E i) := by
  have z : Bundle.wanted seed.packet d₀ i.val := by
    rcases w with e|e
    · exact .inl e
    right
    rw [live₁.stores.color,TF.tone] at e
    split at e
    · assumption
    norm_num at e
  exact ⟨Bundle.mem_pool.mpr ⟨i.val,i.isLt.trans_eq live₁.stores.len.symm,z,rfl⟩,
    Crossing.lookup_at live₁.stores _ i⟩

end NR15.Flag.Aux.Vessel
