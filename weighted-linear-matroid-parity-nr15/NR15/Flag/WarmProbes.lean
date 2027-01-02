import NR15.Flag.WarmArchive
import NR15.Flag.WarmSupported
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

variable {M m₂ : ℕ} {x₂ : Cabinet F} {U₂ : Type} {a₂ : Fold.Panel F}
    {job₂ : Reprice.Task U₂ M} {f₂ : Fin m₂ → U₂} {pay₂ : Fin m₂ → ℤ}
    {q₂ : Fold.Slot x₂} {code₂ : Epoch.Codes}
    {t₂ : Fold.Slot x₂ → ℕ} {pick₂ : Fold.Slot x₂ → Fin M}
    {A₂ : Matrix (Fin M) (Fin M) F} {V₂ : Publication F M (Fin m₂)}
    {s₂ : Fin M → ℤ} {E₂ : Pullback F M} {ξ₂ : Mem ℕ} {alt₂ : Alt A₂}
    {p₂ : Level.Sound M x₂} {P₂ Q₂ : Mix.Reg F M}
    {Y₂ : Fin M → Fin M → F} {z₂ : Mem Card}
    {Ψ₂ : ℕ → Dual F (Fin M → F)}
    {W₂ W₃ W₄ : Chamber.Cell F M m₂} {page₂ page₃ : Note F}
    {T₂ : Mem (Station.Node F M)} {D₂ : Mem (Station.Stroke F M)}
    {B₂ Z₂ : TagTree.Array}
    {r₂ : Profile a₂ x₂ job₂ f₂}
    {α : Fin M → Fin N} {L₁ : Log} {hits : Set (Fin M)}
    {π : (Fin M → F) →ₗ[F] (Fin N → F)}
    {alt : Alt A}
    {clock₀ R₂ h₂ S₂ L₃ J₂ l₂ clock₂ : ℕ}
    {σ₂ τ₂ : Mem ℕ}
    {G₀ G₂ G₃ G₄ : Grid F}
    {q₃ q₄ : Fold.Slot x₂}
    {H₂ : Mem Card} {w₂ : Cassette.Record F}
    {seed₂ : Chamber.Cell F M m₂} {cut₂ : ℕ}
    {X₂ : Mem (Chamber.Cell F M m₂)}
open NR53.Branched.Rescan.Period
open Bottom
variable (now : Atlas δ C A r₁' pay s V ξ σ τ code t₀ pick E Ψ alt R h S L J l clock₀)
    (past₁ : Atlas δ C A₂ r₂ pay₂ s₂ V₂ ξ₂ σ₂ τ₂ code₂ t₂ pick₂ E₂ Ψ₂ alt₂ R₂ h₂ S₂ L₃ J₂ l₂ clock₂)
    (ready : Supply a p q V s E Ψ ξ Y₀ P Q code t₀ z₀ Z cut G₀)
    (ready₂ : Supply a₂ p₂ q₃ V₂ s₂ E₂ Ψ₂ ξ₂ Y₂ P₂ Q₂ code₂ t₂ z₂ Z₂ cut₂ G₂)
    (cold : Seeded a p q s V E Ψ ξ code t₀ pick z₀ Z L₂ seed)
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


local notation "state₀" => ((header₀,live H B L₀ (X₀ n),w₀) : State F)
local notation "run₀" => (((n,1,G),state₀) : Task F)
local notation "chart₂" => ((Ridge.index x₂,σ₂,τ₂,code₂) : Sail.Chart F)
local notation "agenda₂" => ((chart₂,a₂,z₂,ξ₂,Level.count x₂) : Sail.Agenda F)
local notation "crew₂" => (Sail.peers p₂ q₃ s₂ E₂ ξ₂ Q₂ Y₂ agenda₂ pick₂)
local notation "past₂" => (note (Prod.snd w₂) n)

namespace Warm

/-- Both the external physical probes and every archived arm are
supported on surviving axes. -/
structure Held (x : Cabinet F) (w : Log) (b : Station.Node F N) : Prop where
  rows : ∀ i ∈ b.chart.dom, ∀ j, b.chart.atRow i j ≠ 0 → Aux.survives x w j
  arms : ∀ i j, b.arms i j ≠ 0 → Aux.survives x w j

end Warm
variable (retain : Retained x₂ x L₁ α hits)
    (map : ∀ i, Aux.survives x₂ L₁ i → π (axis F i) = axis F (α i))

include now past₁ retain map

theorem carry_entry (e : Lift p₂ p L₁ α q₂ q₀)
    (h : Fold.top q₂ ≤ W₂.level)
    (m : ∀ i ∈ Level.cell x₂ W₂.level W₂.pivot, i ∈ Fold.Body p₂ q₂)
    (r : Chamber.Live x₂ V₂ s₂ W₂) (k : ℕ) :
    Warm.Held x₂ L₁ ((Chamber.node x₂ E₂ W₂).fund k) := by
  constructor
  · intro i v j b
    exact e.row_saved p₂ p past₁.inc retain now.inc past₁.broad now.broad past₁.walk now.walk map h
      (X:=W₂.physical i) (fun t a => m _ ((r.physical _ v).inside t a)) b
  intro i j b
  change Crossing.lookup _ (E₂ W₂.level ∘ W₂.value) i j ≠ 0 at b
  rw [Crossing.lookup] at b
  split at b
  next f =>
    exact e.row_saved p₂ p past₁.inc retain now.inc past₁.broad now.broad past₁.walk now.walk map h
      (X:=W₂.value f.choose) (fun t a => m _ (r.under.loc f.choose t a)) b
  exact (b rfl).elim

variable (first₂ : Beat p₂ q₃ q₂ false 0)
    (skiff₂ : Skiff a₂ p₂ q₂ s₂ V₂ E₂ code₂ t₂ pick₂ z₂ Z₂ Y₂ Q₂ seed₂)
    {B₃ : Mem (Mix.Reg F M)}
    (book₂ : Position C A₂ r₂ pay₂ s₂ V₂ ξ₂ code₂ t₂ pick₂ E₂ Ψ₂ q₃ B₃
      cut₂ z₂ Z₂ G₃ seed₂ J₂ l₂ (Ridge.finish p₂ q₃) T₂ D₂ X₂ H₂ B₂ G₄ w₂)
    (qroot : Ridge.root p q) (qroot₂ : Ridge.root p₂ q₃)
    (rel : Ridge.paired p₂ p L₁ α q₃ q)

local notation "end₀" => (Ridge.time p q (Ridge.base p₂ p L₁ α q))
include first₂ skiff₂ book₂ qroot qroot₂ rel ready₂

theorem retained_rows (positive : 0 < end₀) (good : i ≤ end₀) :
    Warm.Held x₂ L₁ (T₂ i) := by
  cases i with
  | zero =>
    obtain ⟨r,a,c,g,k,_⟩ := concurrent p₂ p past₁.inc retain qroot₂ qroot rel positive
    obtain ⟨rfl,_⟩ := g.unique first₂
    rw [book₂.past _ (Nat.zero_le _),book₂.seed]
    refine carry_entry now past₁ retain map k ?_ ?_ skiff₂.ready _
    · rw [skiff₂.source.lev];exact (Fold.depth p₂ _).trans (Nat.le_succ _)
    intro i h
    exact Fold.shrink _ _ (past₁.seed_core ready₂ first₂ skiff₂ h)
  | succ i =>
    obtain ⟨r,a,c,g,k,_⟩ := concurrent p₂ p past₁.inc retain qroot₂ qroot rel
      (show i < end₀ from good)
    obtain ⟨_,_,v⟩ := book₂.record_at g.bound g
    rw [book₂.past (i+1) g.bound]
    refine carry_entry now past₁ retain map k ?_ ?_ v.ready _
    · rw [v.level,Ramp.heightAt]
      split
      · exact le_rfl
      exact Fold.depth p₂ _
    intro j h
    rw [v.level,v.axis,Ramp.heightAt] at h
    split at h
    · exact Fold.in_body.mpr h
    exact Fold.shrink _ _ (Fold.in_core.mpr h)

open Weave
theorem retained_probes (positive : 0 < end₀)
    {c : Bool} {j : ℕ} {v : Fin M → F}
    (m : Moor.current s₂ (fun i => ξ₂ i.val) T₂ end₀ c j v)
    {i : Fin M} (h : v i ≠ 0) : Aux.survives x₂ L₁ i := by
  have a {k} (h : k ≤ end₀) := retained_rows now past₁ ready₂ retain map first₂ skiff₂ book₂ qroot qroot₂ rel positive h
  rcases m with ⟨k,y,_,_,rfl⟩|⟨_,rfl⟩
  · exact (a le_rfl).rows k y i h
  rw [Weave.archive] at h
  split at h
  next g =>
    have k : g.choose ≤ end₀ := (g.choose_spec).elim (fun y => y.1.le) (fun y => y.1.le)
    exact (a k).arms j i h
  exact (h rfl).elim
end NR15.Flag.Aux.Vessel
