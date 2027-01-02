import NR15.Flag.VesselShelf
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
local notation "form₀" => (Wedge.Form.val (matrixForm alt))
local notation "table₁" => (Mix.armShelf (Chamber.Cell.packet seed))
local notation "alias₁" => (cargo E seed)
local notation "join₁" => (Mix.union M₀ table₁)
local notation "pre₁" => (P ⊔ alias₁)
local notation "key₁" => (Splice.mark first₀)
local notation "aud₁" => (Splice.audience (Fold.book x,Fin.val q₀))
local notation "tests₁" => (Mix.Relabel.tests aud₁ table₁ key₁ L₀)
local notation "cover₁" => (Mix.Relabel.copy M₀ table₁ key₁ G)
local notation "new₁" => (Ramp.refill p q (Prod.fst code) t₀ 0 E seed)
local notation "stand₁" => (resting (Chamber.Cell.pivot seed) new₁)
local notation "inv₁" =>
  (Inv C A r pay s V ξ code t₀ pick E Ψ q crew₀ cut z₀ Z tests₁ seed J l header₀)

variable {d c : Bool} {v : Fin N → F}
variable {T₀ : Mem (Station.Node F N)} {D₀ : Mem (Station.Stroke F N)}
    {x₀ : State F}
    (init₁ : T₀ 0 = Ramp.refill p q code.1 t₀ 0 E seed)
local notation "all₁" => (Ramp.Rack.scope crew₀ 0 (Ridge.finish p q))
local notation "start₁" => ((header₀,live z₀ Z tests₁ seed,startup F (Chamber.Cell.packet seed)) : State F)
variable {X₀ : Mem (Chamber.Cell F N m)} {H : Mem Card} {B : TagTree.Array}
    {L₁ : Grid F} {w₀ : Cassette.Record F} {W₀ : Chamber.Cell F N m}
    {D : Station.Stroke F N} {B' : Mem (Mix.Reg F N)}

local notation "end₁" => (Ridge.finish p q)
local notation "after₁" => (X₀ end₁)
local notation "state₁" => ((header₀,live H B L₁ after₁,w₀) : State F)
variable (done₁ : Position C A r pay s V ξ code t₀ pick E Ψ q B'
      cut z₀ Z L₂ seed J l (Ridge.finish p q) T₀ D₀ X₀ H B L₁ w₀)
    (cf : Coffer p code.1 t₀ s ξ E V Ψ q (Ridge.late q) W₀ D B L₁)
local notation "body₁" => (Fold.Body p q)

local notation "seat₁" => (Prod.fst (Prod.snd (Prod.fst w₀)))
local notation "arms₁" => (Chamber.Cell.packet after₁)
local notation "asset₁" => (rows p q s ξ Y₀ ⊔ (alias₁ ⊔ all₁))
local notation "look₁" => (Ramp.Pocket.input seat₁ (Chamber.Cell.packet seed) list₀ end₁)
local notation "out₁" => (Ramp.Pocket.output seat₁ arms₁)
local notation "give₁" => (outgoing p q s ξ E after₁)

variable (result : Position C A r pay s V ξ code t₀ pick E Ψ q
      (Sail.peers p q s E ξ Q Y₀ ((Ridge.index x,σ,τ,code),a,z₀,ξ,Level.count x) pick)
      cut z₀ Z L₂ seed J l (Ridge.finish p q) T₀ D₀ X₀ H B L₁ w₀)

include env ready₁
theorem Atlas.staged : asset₁ ≤ pre₁ := by
  rintro c i v (⟨j,m,rfl,w,rfl⟩|g|g)
  · exact .inl (ready₁.welcome.columns _ _ w)
  · exact .inr g
  exact .inl (env.columns ready₁ (o:=0) (t:=end₁) (by rw [Nat.zero_add]) c i v g)

include first skiff init₁ in
theorem Atlas.origin_frame :
    Moor.current s uid₀ T₀ 0 ≤ asset₁ := by
  have e := direct_zero (T₀:=T₀) (s:=s) (ξ:=ξ)
  rw [init₁] at e
  refine e.trans ?_
  rintro c i v (⟨j,m,rfl,w,rfl⟩|g)
  · have core := env.seed_core ready₁ first skiff m
    exact Or.inl ⟨j,first.sub.2.2 (Fold.shrink _ _ core),rfl,w,
      (physical_row skiff m).symm⟩
  exact Or.inr (Or.inl g)

include result
theorem Atlas.entering :
    Moor.incoming s uid₀ T₀ D₀ 0 (0+end₁) ≤ asset₁ := by
  rw [Nat.zero_add]
  rintro c j y ⟨i,_,u,t⟩
  refine .inr (.inr ⟨i,u,?_⟩)
  rw [Nat.zero_add]
  exact result.course.arrivals i u c j y ⟨i,le_rfl,Nat.lt_succ_self _,t⟩

include clear valid in
theorem Atlas.input_index : Mix.Indexed look₁ asset₁ :=
  (input_records env ready₁ result).indexed (by
    intro c d i u v l h
    exact combined clear valid _ _ _ _ _ (env.staged ready₁ _ _ _ l) (env.staged ready₁ _ _ _ h))

end NR15.Flag.Aux.Vessel
