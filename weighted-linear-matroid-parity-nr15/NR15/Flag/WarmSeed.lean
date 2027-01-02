import NR15.Flag.VesselEquipped
import NR15.Flag.WarmCompanion
import NR15.Flag.WarmLayer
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

section
variable {U₁ H₁ : Type} [Fintype U₁]
    {D' : Skew.Family F (Fin N) U₁} {R' : Hubs D' H₁}
    {p' : Fin N → ℤ} {h' : Fin N → Pile F}
    {P' : H₁ → FamilyOut F (Fin N)} {T' : Set H₁}
    {z' : Layer R' p' s h' P'} {q' : z'.Tops → Tagged F (Fin N) (Fin m)} {k' : H₁}
    {b' : ↥(TF.Children z' k')}
    (c : Bottom p q₀ A job f pay V T' z' q' k')
    (tip₁ : tip b' = pick q₀)

include now ready first c in
theorem Atlas.start_scene :
    ∃ D : ChildrenAt z' k' → Ledger F N (Fin m),
      Scene x A job f pay V (Fold.bot q₀) T' z' q' k' D := by
  have h := before_origin (pick:=pick) now.age ready.outside now.means.dims first
  have g (l : ChildrenAt z' k') : ∃ d, AtCell x V s entryAt₀ (tip l) d := by
    obtain ⟨W,d⟩ := Bottom.supply (p₀:=aim₀) (l:=l) (n:=dock₀) (U₀:=z₀)
      r₁' now.dye ready.leaves ((max_le now.means.dims now.high).trans (Sail.address_high p q₀ t₀ _))
      c now.walk now.broad h (.self _ _) (fun _ _ => rfl) le_rfl (fun _ _ _ => rfl)
      (fun _ f _ => lower_only first f)
    obtain ⟨_,m⟩ := d.card
    exact ⟨_,m.valid⟩
  choose D w using g
  exact ⟨D,c.u,c.live,c.room,now.dye.binary,p.own,r₁'.sums,w⟩

include r₁' c tip₁ in
theorem first_packet :
    Wharf.target first₀ = Wharf.packet first₀ tip₀ := by
  change (Deck.row (Wharf.cargo first₀) (Wharf.center aim₀)).2 = _
  have e : Wharf.center aim₀ = Bottom.name b' := congrArg Fin.val tip₁.symm
  rw [e]
  exact congrArg Prod.snd (Bottom.at_row (U₀:=z₀) (p₀:=aim₀) (n:=dock₀) r₁' c b') |>.trans
    (congrArg (Wharf.packet first₀) (congrArg Fin.val tip₁))
end

include now past₁ first first₂ ready ready₂ env
set_option maxHeartbeats 640000 in
theorem Companion.starting :
    serv₀ ∧ Wharf.target first₀ = Wharf.target first₂₂ := by

  have e₂ := past₁.inc (Fold.bot q₂) (Nat.zero_le _) (Fold.hub p₂ q₂)
    (Fold.wide (Fold.depth p₂ q₂) le_rfl)
  obtain ⟨U₂,H₂,u₂,D₂,R₂,y₂,h₂,P₂,T₂,z₂,k₂,v₂,_,_⟩ :=
    past₁.walk.step _ (Nat.zero_le _) ⟨_,e₂⟩
  have eq₂ := v₂.same (Fold.in_core.mp (Fold.bottom p₂ q₂))
  have c₂ : Bottom p₂ q₂ A₂ job₂ f₂ pay₂ V₂ T₂ z₂ k₂ (R₂.ofAxis (Fold.hub p₂ q₂)) :=
    ⟨v₂,eq₂,by rw [eq₂];exact e₂⟩
  obtain ⟨j₂,_,piv₂⟩ := Bottom.elect r₂ c₂ (past₁.worth q₂)
  obtain ⟨_,scene₂⟩ := past₁.start_scene ready₂ first₂ c₂

  have e₁ := now.inc (Fold.bot q₀) (Nat.zero_le _) (Fold.hub p q₀)
    (Fold.wide (Fold.depth p q₀) le_rfl)
  obtain ⟨U₁,H₁,u₁,D₁,R₁,y₁,h₁,P₁,T₁,z₁,k₁,v₁,_,_⟩ :=
    now.walk.step _ (Nat.zero_le _) ⟨_,e₁⟩
  have r₁ := v₁.same (Fold.in_core.mp (Fold.bottom p q₀))
  have c₁ : Bottom p q₀ A job f pay V T₁ z₁ k₁ (R₁.ofAxis (Fold.hub p q₀)) :=
    ⟨v₁,r₁,by rw [r₁];exact e₁⟩
  obtain ⟨j₁,_,t₁⟩ := Bottom.elect r₁' c₁ (now.worth q₀)
  obtain ⟨_,scene₁⟩ := now.start_scene ready first c₁
  obtain ⟨I,r⟩ := rigid_bottom scene₂ scene₁ env.growth env.aligned env.step env.shade
    c₂.here c₁.here rfl rfl
  have m : tip (I j₂) = pick q₀ := (r.heads j₂).trans ((congrArg α piv₂).trans env.choice.symm)
  have g : serv₀ := by
    have a : tip₂ = Bottom.name j₂ := congrArg Fin.val piv₂.symm
    have b : tip₀ = Bottom.name (I j₂) := congrArg Fin.val m.symm
    rw [a,b]
    exact Relation.served r₂ r₁' c₂ c₁ r.toRelation env.growth env.aligned env.step env.leg
      env.supplied.low (fun i j h h' _ t => env.supplied.access i j h h' (lower_only first₂ h) t)
  rw [first_packet (r₁':=r₁') c₁ t₁,first_packet (r₁':=r₂) c₂ piv₂]
  exact ⟨g,g.dup rfl rfl (no_pin first₂) (no_pin first) env.width env.base⟩

end NR15.Flag.Aux.Vessel
