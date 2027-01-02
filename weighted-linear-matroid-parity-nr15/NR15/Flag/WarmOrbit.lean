import NR15.Flag.WarmReenact
import NR15.Flag.WarmReplay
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


local notation "state₀" => ((header₀,live H Z L₀ (X₀ n),w₀) : State F)
local notation "run₀" => (((n,1,fun _ _ => 0),state₀) : Task F)
local notation "chart₂" => ((Ridge.index x₂,σ₂,τ₂,code₂) : Sail.Chart F)
local notation "agenda₂" => ((chart₂,a₂,z₂,ξ₂,Level.count x₂) : Sail.Agenda F)
local notation "crew₂" => (Sail.peers p₂ q₃ s₂ E₂ ξ₂ Q₂ Y₂ agenda₂ pick₂)
local notation "past₂" => (note (Prod.snd w₂) n)

local notation "end₀" => (Ridge.time p q (Ridge.base p₂ p L₁ α q))
local notation "rate₀" => (Warm.tally δ (Prod.fst code) R h S L p q)
local notation "st₀" => ((end₀,Prod.fst L₁,Prod.snd w₂) : Warm.Control F)
variable (qroot : Ridge.root p q)
    (qroot₂ : Ridge.root p₂ q₃)
    (paired₀ : Ridge.paired p₂ p L₁ α q₃ q)
    (retain : Retained x₂ x L₁ α hits)
    (link : ∀ q₂ q₀, under p₂ q₃ q₂ → under p q q₀ → Lift p₂ p L₁ α q₂ q₀ →
      Companion p₂ p L₁ hits α π q₂ q₀ t₂ t₀ pick₂ pick E₂ E s₂ s
        a₂ a code₂ code Q₂ Q z₂ z₀ ∧
      ∀ i ∈ Fold.Core p₂ q₂ \ Fold.Cell p₂ q₂ (pick₂ q₂), Y₀ (α i) = π (Y₂ i))
    (book₂ : Position C A₂ r₂ pay₂ s₂ V₂ ξ₂ code₂ t₂ pick₂ E₂ Ψ₂ q₃
      (Sail.peers p₂ q₃ s₂ E₂ ξ₂ Q₂ Y₂ (((Ridge.index x₂,σ₂,τ₂,code₂),a₂,z₂,ξ₂,Level.count x₂)) pick₂)
      cut₂ z₂ Z₂ G₃ seed₂ J₂ l₂ (Ridge.finish p₂ q₃) T₂ D₂ X₂ H₂ B₂ G₄ w₂)
    (letters : ∀ i < Ridge.finish p₂ q₃, TagTree.Agrees B₂ Z (X₂ (i+1)).limit)
include now past₁ ready ready₂ cold qroot qroot₂ paired₀ retain link book₂ letters

set_option maxHeartbeats 600000 in
theorem reopen
    (v : Position C A r₁' pay s V ξ code t₀ pick E Ψ q crew₀
      cut z₀ Z L₂ seed J l n T₀ D₀ X₀ H Z L₀ w₀)
    (match₀ : Coupled x₂ x E₂ E α π (X₂ n) (X₀ n))
    (limit : (X₀ n).limit = (X₂ n).limit)
    (stop : n < end₀) :
    Repeated δ R h S L C A r₁' pay s V ξ code t₀ pick E Ψ q crew₀ cut z₀ Z L₂ seed
      J l n header₀ D₀ X₀ Z x₂ E₂ α π (X₂ (n+1)) (D₂ n)
      (Warm.repeatAt δ L₁.1) (run₀,past₂) := by
  obtain ⟨q₂,q₀,d,h₂,b,h₀⟩ := concurrent p₂ p past₁.inc retain qroot₂ qroot paired₀ stop
  obtain ⟨env,moving⟩ := link _ _ h₂.sub h₀.sub b
  obtain ⟨W₃,U,T,past,w⟩ := book₂.file_split h₂.bound h₂ (letters n h₂.bound)
  exact reenact h₀ now past₁ ready ready₂ cold env v past match₀ moving limit w h₂ rfl


variable (v₀' : Position C A r₁' pay s V ξ code t₀ pick E Ψ q
      (Sail.peers p q s E ξ Q Y₀ (((Ridge.index x,σ,τ,code),a,z₀,ξ,Level.count x)) pick)
      cut z₀ Z L₂ seed J l 0 T₀ D₀ X₀ z₀ Z L₂ w₀)
    (seeded₀ : Coupled x₂ x E₂ E α π seed₂ seed)
    (limit₀ : seed.limit = seed₂.limit)
local notation "state₁" => ((header₀,live z₀ Z L₂ seed,w₀) : State F)

include v₀' seeded₀ limit₀

set_option maxHeartbeats 750000 in
theorem orbit (stop : n ≤ end₀) :
    ∃ T D X H₁ G₁ w u,
      Position C A r₁' pay s V ξ code t₀ pick E Ψ q crew₀ cut z₀ Z L₂ seed
        J l n T D X H₁ Z G₁ w ∧
      u ≤ rate₀ n ∧
      Run.Walk (Warm.click δ) (st₀,0,state₁)
        (st₀,n,header₀,live H₁ Z G₁ (X n),w) u n ∧
      (∀ i ≤ n, Coupled x₂ x E₂ E α π (X₂ i) (X i) ∧ (X i).limit = (X₂ i).limit) ∧
      ∀ i < n, Pulse.Echo (D i).entry.1 (D₂ i).entry.1 := by
  induction n with
  | zero =>
    refine ⟨_,_,_,_,_,_,0,v₀',by rw [Warm.tally_zero],?_,?_,fun i h => (Nat.not_lt_zero _ h).elim⟩
    · rw [v₀'.seed]
      exact .nil _
    intro i h
    rw [Nat.eq_zero_of_le_zero h,v₀'.seed,book₂.seed]
    exact ⟨seeded₀,limit₀⟩
  | succ n ih =>
    obtain ⟨T,D,X,H,G,w,u,v,fee,trace,rel,echo⟩ := ih (Nat.le_of_succ_le stop)
    obtain ⟨T',D',X',H',G',w',v',debit,c,z,y,e,f⟩ :=
      reopen now past₁ ready ready₂ cold qroot qroot₂ paired₀ retain link book₂ letters
        v (rel n le_rfl).1 (rel n le_rfl).2 stop
    have click : Warm.click δ (st₀,n,header₀,live H Z G (X n),w)
        (st₀,n+1,header₀,live H' Z G' (X' (n+1)),w')
        (Ramp.cash δ code.1 R h S L p q (Ramp.law D') n 1) :=
      ⟨decide_eq_true (show n < end₀ from stop),rfl,rfl,debit⟩
    refine ⟨_,_,_,_,_,_,_,v',?_,trace.trans (.one click),?_,?_⟩
    · exact (add_le_add fee le_rfl).trans (Warm.tally_next now.means _)
    · intro i h
      by_cases g : i = n+1
      · subst i
        exact ⟨c,z⟩
      rw [f i (by omega)]
      exact rel i (by omega)
    intro i h
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h|h
    · rw [e i h]
      exact echo i h
    exact h.symm ▸ y

end NR15.Flag.Aux.Vessel

