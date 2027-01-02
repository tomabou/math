import NR15.Flag.WarmCoupled
import NR15.Flag.WarmParallel
import NR15.Flag.VesselEquipped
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

open Weave
namespace Warm

/-- A single chronological correspondence suffices for every archived
arm, even when a label occurs at several adjacent stages. -/
structure Trace (π : (Fin M → F) →ₗ[F] (Fin N → F))
    (T₂ : Mem (Station.Node F M)) (T₀ : Mem (Station.Node F N)) (n : ℕ) : Prop where
  packets : ∀ i ≤ n, (T₀ i).list = (T₂ i).list
  arms : ∀ i ≤ n, ∀ j, (T₀ i).arms j = π ((T₂ i).arms j)

local notation "names₂" => (Station.Node.list ∘ T₂)
local notation "names₀" => (Station.Node.list ∘ T₀)
local notation "values₂" => (Station.Node.arms ∘ T₂)
local notation "values₀" => (Station.Node.arms ∘ T₀)
variable (tr : Trace π T₂ T₀ n)
include tr

theorem Trace.saved (d : Bool) (j : ℕ) :
    j ∈ Weave.saved names₀ d n ↔ j ∈ Weave.saved names₂ d n := by
  rw [mem_saved,mem_saved]
  constructor
  · rintro ⟨i,t,u⟩
    exact ⟨i,t,by simpa only [Function.comp_apply,tr.packets i t] using u⟩
  rintro ⟨i,t,u⟩
  exact ⟨i,t,by simpa only [Function.comp_apply,tr.packets i t] using u⟩

theorem Trace.final (d : Bool) :
    Weave.Last names₀ d n = Weave.Last names₂ d n := by
  ext i j
  by_cases e : i < n
  · simp only [Weave.Last,Weave.closed,Function.comp_apply,tr.packets n le_rfl,
      tr.packets i e.le,tr.packets (i+1) e]
  simp only [Weave.Last,e,false_and,Function.comp_apply,tr.packets n le_rfl]

theorem Trace.archive (d : Bool) (j : ℕ) :
    Weave.archive names₀ d values₀ n j = π (Weave.archive names₂ d values₂ n j) := by
  rw [Weave.archive,Weave.archive,tr.final d]
  split
  next g =>
    have h : g.choose ≤ n := (g.choose_spec).elim (fun y => y.1.le) (fun y => y.1.le)
    exact tr.arms _ h _
  exact (map_zero π).symm

theorem Trace.stable (d : Bool) (j : ℕ) (v : Fin N → F) :
    Mix.cabinet names₀ values₀ n d j v ↔
      ∃ w, Mix.cabinet names₂ values₂ n d j w ∧ π w = v := by
  unfold Mix.cabinet
  rw [tr.saved,tr.archive]
  constructor
  · rintro ⟨c,b⟩
    exact ⟨_,⟨c,rfl⟩,b⟩
  rintro ⟨w,⟨c,rfl⟩,b⟩
  exact ⟨c,b⟩

theorem Trace.same {X : Mix.Shelf}
    (s : Mix.Same X (Mix.Pack.shelf (n,names₂))) :
    Mix.Same X (Mix.Pack.shelf (n,names₀)) := by
  refine ⟨s.orderly,?_⟩
  intro d i
  rw [s.equal,Mix.Pack.name,Mix.Pack.name,tr.saved]

end Warm

variable (book₀ : Position C A r₁' pay s V ξ code t₀ pick E Ψ q B'
      cut z₀ Z L₂ seed J l n T₀ D₀ X₀ H B L₀ w₀)
    {B₃ : Mem (Mix.Reg F M)}
    (book₂ : Position C A₂ r₂ pay₂ s₂ V₂ ξ₂ code₂ t₂ pick₂ E₂ Ψ₂ q₃ B₃
      cut₂ z₂ Z₂ G₃ seed₂ J₂ l₂ (Ridge.finish p₂ q₃) T₂ D₂ X₂ H₂ B₂ G₄ w₂)
    (coupled : ∀ i ≤ n, Coupled x₂ x E₂ E α π (X₂ i) (X₀ i) ∧ (X₀ i).limit = (X₂ i).limit)
    (prev : n ≤ Ridge.finish p₂ q₃)

include book₀ book₂ coupled prev in
theorem Position.transcript : Warm.Trace π T₂ T₀ n := by
  constructor
  · intro i h
    rw [book₀.past _ h,book₂.past _ (h.trans prev)]
    exact (coupled i h).1.packet
  intro i h j
  rw [book₀.past _ h,book₂.past _ (h.trans prev)]
  exact (coupled i h).1.arms j

include book₀ in
theorem Position.record_at {i : ℕ} (u : i < n) (b : Beat p q q₀ d i) :
    ∃ B₁ G₁, Coffer p code.1 t₀ s ξ E V Ψ q₀ d (X₀ (i+1)) (D₀ i) B₁ G₁ := by
  obtain ⟨_,_,_,h,_⟩ := book₀.log.saved i u q₀ d b
  exact ⟨_,h.result⟩

/-- Identifying the physical end surface is separate from relabeling the
arm archive, since physical labels in the surrounding state may move. -/
structure Warm.Range (x₂ : Cabinet F) (L₁ : Log) (α : Fin M → Fin N)
    (π : (Fin M → F) →ₗ[F] (Fin N → F))
    (T₂ : Mem (Station.Node F M)) (T₀ : Mem (Station.Node F N)) (n : ℕ) : Prop
    extends Warm.Trace π T₂ T₀ n where
  domain : (T₀ n).chart.dom = α '' (T₂ n).chart.dom
  active : ∀ j ∈ (T₂ n).chart.dom, Aux.survives x₂ L₁ j
  value : ∀ j ∈ (T₂ n).chart.dom, (T₀ n).chart.atRow (α j) = π ((T₂ n).chart.atRow j)

theorem Warm.Range.mono {T₁ : Mem (Station.Node F N)}
    (u : Warm.Range x₂ L₁ α π T₂ T₀ n) (v : ∀ i ≤ n, T₀ i = T₁ i) :
    Warm.Range x₂ L₁ α π T₂ T₁ n := by
  refine ⟨⟨?_,?_⟩,?_,u.active,?_⟩
  · intro i h; rw [← v i h];exact u.packets i h
  · intro i h; rw [← v i h];exact u.arms i h
  · rw [← v n le_rfl];exact u.domain
  rw [← v n le_rfl]; exact u.value

include book₀ book₂ coupled prev past₁
theorem Position.synchronized (old : Beat p₂ q₃ q₂ d i) (fresh : Beat p q q₀ d i)
    (lift : Lift p₂ p L₁ α q₂ q₀) (retain : Retained x₂ x L₁ α hits)
    (last : n=i+1) :
    Warm.Range x₂ L₁ α π T₂ T₀ n := by
  subst n
  have c := book₀.transcript book₂ coupled prev
  obtain ⟨_,_,v⟩ := book₀.record_at (Nat.lt_succ_self _) fresh
  obtain ⟨_,_,v₂⟩ := book₂.record_at old.bound old
  have dom : (T₀ (i+1)).chart.dom = ↑(Ridge.finalArea p q₀ d) := by
    rw [book₀.index]
    exact v.toRim.area
  have dom₂ : (T₂ (i+1)).chart.dom = ↑(Ridge.finalArea p₂ q₂ d) := by
    rw [book₂.past _ prev]
    exact v₂.toRim.area
  constructor
  · exact c
  · rw [dom,dom₂,← Finset.coe_image]
    cases d
    · exact congrArg (fun t : Finset (Fin N) => (↑t : Set (Fin N))) (lift.core p₂ p past₁.inc retain).symm
    exact congrArg (fun t : Finset (Fin N) => (↑t : Set (Fin N))) (lift.body p₂ p past₁.inc retain).symm
  · rw [dom₂]
    intro j h
    apply lift.survives p₂ p past₁.inc retain
    cases d
    · exact Fold.shrink _ _ h
    exact h
  rw [book₀.index,book₂.past _ prev]
  exact (coupled _ le_rfl).1.physical

end NR15.Flag.Aux.Vessel
