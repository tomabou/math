import NR15.Flag.WarmSeed
import NR15.Flag.WarmCoupled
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

variable (env : Companion p₂ p L₁ hits α π q₂ q₀ t₂ t₀ pick₂ pick E₂ E s₂ s
    a₂ a code₂ code Q₂ Q z₂ z₀)
    (first : Beat p q q₀ false 0) (first₂ : Beat p₂ q₃ q₂ false 0)
    (skiff : Skiff a p q₀ s V E code t₀ pick z₀ Z Y₀ Q seed)
    (skiff₂ : Skiff a₂ p₂ q₂ s₂ V₂ E₂ code₂ t₂ pick₂ z₂ Z₂ Y₂ Q₂ seed₂)
local notation "aim₂" => (Sail.heading code₂ p₂ t₂ pick₂ q₂)
local notation "first₂₂" => (Sail.sailing a₂ z₂ aim₂ q₂)
local notation "tip₀" => (Fin.val (pick q₀))
local notation "tip₂" => (Fin.val (pick₂ q₂))
local notation "entryAt₀" => (Fold.bot q₀ + 1)
local notation "entryAt₂" => (Fold.bot q₂ + 1)
local notation "serv₀" => (Wharf.Served Q₂ Q π first₂₂ first₀ tip₂ tip₀)

include now past₁ first₂ ready₂ env skiff₂ skiff

theorem Companion.start_inside (i : Fin M) (m : i ∈ Level.cell x₂ seed₂.level seed₂.pivot) :
    α i ∈ Level.cell x seed.level seed.pivot := by
  have t := past₁.seed_core ready₂ first₂ skiff₂ m
  have b := Fold.shrink p₂ q₂ t
  rw [skiff.source.lev,skiff.source.pin,env.choice]
  rw [skiff₂.source.lev,skiff₂.source.pin] at m
  constructor
  · have w := (env.step.linked p₂ p env.growth env.aligned b).2
    have e := env.step.length p₂ p
    rw [← now.walk.exact p now.broad now.inc]
    have k := Ridge.vicinity p₂ (Fold.in_core.mp t) (Fold.wide (Fold.depth p₂ q₂) le_rfl)
    omega
  exact (env.step.ends p₂ p env.growth env.aligned).children i t _ m.2

omit now in
theorem Companion.start_columns
    (alias₀ : seed.packet = seed₂.packet)
    (read : ∀ (i : Fin seed₂.data.n) (j : Fin seed.data.n), i.val = j.val →
      E entryAt₀ (seed.value j) = π (E₂ entryAt₂ (seed₂.value i))) :
    Cloned α seed₂.data seed.data := by
  have a := skiff₂.ready.stores
  have b := skiff.ready.stores
  refine ⟨a.len.symm.trans ((congrArg Bundle.count alias₀.symm).trans b.len),?_⟩
  intro i j h
  have narrow (t) (m : seed₂.value i t ≠ 0) : t ∈ Fold.Core p₂ q₂ :=
    past₁.seed_core ready₂ first₂ skiff₂ (skiff₂.ready.under.loc i t m)
  have l := env.step.length p₂ p
  have e : seed.value j = send F α (seed₂.value i) :=
    (env.exchange.post p₂ _ narrow _ l).mp (read i j h)
  have price : seed.data.price j = seed₂.data.price i := by rw [a.price,b.price,h,alias₀]
  have inj := env.step.inj p₂ p env.growth env.aligned
  let S := (↑(Fold.Body p₂ q₂) : Set (Fin M))
  have sub : seed₂.value i ∈ zone F S := zone_iff.mpr fun t c => Fold.shrink p₂ q₂ (narrow t c)
  have t₀ := skiff₂.source.under.price i
  have t₁ := skiff.source.under.price j
  have small (t) (m : seed₂.data.column i t ≠ 0) : t ∈ Fold.Core p₂ q₂ := by
    rw [t₀.exact] at m
    split at m
    · exact narrow _ m
    exact (m rfl).elim
  have sub' : seed₂.data.column i ∈ zone F S := zone_iff.mpr fun t c => Fold.shrink p₂ q₂ (small t c)
  funext t
  by_cases m : t ∈ α '' S
  · obtain ⟨t,y,rfl⟩ := m
    rw [send_at inj sub' y,t₁.exact,t₀.exact,price,e,send_at inj sub y]
    by_cases k : seed₂.value i t = 0
    · simp [k]
    have w : wageOn N x entryAt₀ (α t) = wageOn M x₂ entryAt₂ t := by
      apply Eq.symm
      exact env.step.wage p₂ p env.growth env.aligned y
        ((Fold.depth p₂ q₂).trans (Nat.le_succ _))
        (Ridge.vicinity p₂ (Fold.in_core.mp (narrow t k))
          (Fold.wide (Fold.depth p₂ q₂) le_rfl)) (by omega)
    rw [w]
  have y : send F α (seed₂.value i) t = 0 :=
    by_contradiction fun h => m (zone_iff.mp (send_zone α sub) _ h)
  have z : send F α (seed₂.data.column i) t = 0 :=
    by_contradiction fun h => m (zone_iff.mp (send_zone α sub') _ h)
  rw [z,t₁.exact,e,y]
  simp

include ready first
omit now past₁ first first₂ env in
theorem seed_wires (served : serv₀)
    (i : Fin seed₂.data.n) (j : Fin seed.data.n) (e : i.val = j.val) :
    E entryAt₀ (seed.value j) = π (E₂ entryAt₂ (seed₂.value i)) := by
  obtain ⟨_,m⟩ := skiff₂.source.card
  obtain ⟨v,u,u'⟩ := served.reads i.val (i.isLt.trans_eq m.stores.len.symm)
  have a := skiff₂.source.arms i false (.inl rfl)
  have b := skiff.source.arms j false (.inl rfl)
  rw [served.arm,← e] at b
  rw [ready.clean.valid _ _ _ _ _ b u',ready₂.clean.valid _ _ _ _ _ a u]

set_option maxHeartbeats 560000 in
theorem Companion.launch
    (moving : ∀ i ∈ Fold.Core p₂ q₂, Y₀ (α i) = π (Y₂ i)) :
    Coupled x₂ x E₂ E α π seed₂ seed ∧ seed.limit = seed₂.limit := by
  obtain ⟨served,alias₀⟩ := env.starting now past₁ ready ready₂ first first₂
  have pk := skiff.list.trans (alias₀.trans skiff₂.list.symm)
  have arms := seed_wires ready ready₂ skiff skiff₂ served
  have data := env.start_columns past₁ ready₂ first₂ skiff skiff₂ pk arms
  have inside := env.start_inside now past₁ ready₂ first₂ skiff skiff₂
  refine ⟨Coupled.make ?_ (skiff.empty.trans skiff₂.empty.symm) pk data inside ?_ ?_,?_⟩
  · rw [skiff.source.pin,skiff₂.source.pin,env.choice]
  · intro i m
    have h := inside i m
    have t := past₁.seed_core ready₂ first₂ skiff₂ m
    rw [skiff.source.lev,skiff.source.pin] at h
    rw [skiff₂.source.lev,skiff₂.source.pin] at m
    rw [skiff.source.lev,skiff₂.source.lev,skiff.source.rows _ h,skiff₂.source.rows _ m]
    exact moving i t
  · rw [skiff.source.lev,skiff₂.source.lev]
    exact arms
  rw [skiff.bound,skiff₂.bound,env.beginAt]
end NR15.Flag.Aux.Vessel
