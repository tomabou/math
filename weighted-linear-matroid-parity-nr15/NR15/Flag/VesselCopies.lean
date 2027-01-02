import NR15.Flag.VesselSkiff
import NR15.Flag.VesselWelcome
import NR15.Flag.VesselCenter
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

variable (v : Position C A r₁' pay s V ξ code t₀ pick E Ψ q B'
      cut z₀ Z L₂ seed J l n T₀ D₀ X₀ H B L₀ w₀)
    (ahead : Ahead p q code.1 t₀ cut n)
    (piece : Printed C A r₁' pay s V ξ code t₀ pick E Ψ q₀ d W₀ W₁ D B n J l (D₀ (n-1)) (B' n) u)
    (prior : Chamber.face (X₀ n) = Chamber.face W₀)
    (small : (X₀ n).limit ≤ W₀.limit)
    (ρ : Ramp.Rota p q code.1 s ξ pick Q shelf B')
    (means : Chamber.Means δ p code.1 R h S L J l)
    (off : Outside p q₀ d ξ W₁ L₀ u.1.2)
    (retain : ∀ i < n, note u.2 i = note w₀.2 i)
    {w₂ : Cassette.Record F}


open Bottom
variable {clock₀ : ℕ}
    (age : Clock p t₀ clock₀)
    (cal : Begins x A job f pay s V 0) (inc : Growing N x 0) (dye : Paint x s)
    (heavy : Beat p q q₀ false n)

local notation "aim₀" => (Sail.heading code p t₀ pick q₀)
local notation "boat₀" => (Sail.sailing a H aim₀ q₀)
local notation "dock₀" => (Wharf.beginAt aim₀)
local notation "uid₀" => (fun i : Fin N => ξ i.val)

variable (outside : Vessel.OutsideData p q V s E Y₀ Q code t₀ z₀ Z cut)
    (linked : Ridge.Linked p q pick)

open NR53.Branched.Rescan.Period
variable {alt : Alt A} (walk : Tide x A job f pay s V alt E 0)
    (broad : Bound.Broad N x)
    (dims : N ≤ code.1) (high : m ≤ code.1)
    (leaves : Identifies a Z m) (size : m ≤ cut)
    (bound : ∀ i : Fin N, Epoch.raw code i.val < 3*code.1)
    (inj : Function.Injective (fun i : Fin N => Epoch.raw code i.val))
    (begin₀ : Seeded a p q s V E Ψ ξ code t₀ pick z₀ Z L₂ seed)
    {U₁ H₁ : Type} [Fintype U₁]
    {D' : Skew.Family F (Fin N) U₁} {R' : Hubs D' H₁}
    {p' : Fin N → ℤ} {h' : Fin N → Pile F}
    {P' : H₁ → FamilyOut F (Fin N)} {T' : Set H₁}
    {z' : Layer R' p' s h' P'} {q' : z'.Tops → Tagged F (Fin N) (Fin m)} {k' : H₁}
    {b' : ↥(TF.Children z' k')}
    (c : Bottom p q₀ A job f pay V T' z' q' k')
    (best : Best p q₀ z' k' b')
    (tip₁ : tip b' = pick q₀)

local notation "first₀" => (Sail.sailing a z₀ aim₀ q₀)
local notation "inputs₀" => (arriving s ξ Q first₀ p q₀ (pick q₀) Y₀)
local notation "chart₀" => ((Ridge.index x,σ,τ,code) : Sail.Chart F)
local notation "agenda₀" => ((chart₀,a,z₀,ξ,Level.count x) : Sail.Agenda F)
local notation "survey₀" => ((agenda₀,Sail.plan (Ridge.index x,q.val)) : Sail.Survey F)

local notation "header₀" => (head survey₀ (lists x a) (S*h) l)

local notation "job₀" => ((header₀,live H B L₀ (X₀ n),w₀) : State F)
local notation "run₀" => (((n,1,G),job₀) : Task F)
local notation "fee₀" => (Chamber.due δ (Prod.fst code) R h S L p q₀)

local notation "new₀" => (save (run₀,u))
local notation "inv₀" =>
  (Inv C A r₁' pay s V ξ code t₀ pick E Ψ q B' cut z₀ Z L₂ seed J l header₀)
local notation "form₀" => (Wedge.Form.val (matrixForm alt))
local notation "fringe₀" => (Flood.fringeRows x p q₀ s E ξ)
local notation "input₀" => (Moor.Active form₀ (B' n) (Moor.current s uid₀ T₀ n) G)

variable (real : Torch.Actual p E Ψ) (ok : NR15.Root.TF.Sound F C)

variable (worth : ∀ r, Bottom.Worth p r (pick r))
    (keys : ∀ i : Fin N, ξ i.val = Zone.physical code.1 i.val)
    (clean : Ramp.Remote code.1 (rank p q) ξ Q)
    (deck : Sail.Decked p q code.1 s E ξ Q Y₀
      (((Ridge.index x,σ,τ,code),a,z₀,ξ,Level.count x)) pick)
local notation "crew₀" => (Sail.peers p q s E ξ Q Y₀ agenda₀ pick)
local notation "list₀" => (Sail.listing survey₀)

variable (first : Beat p q q₀ false 0)

local notation "live₁" => (Wharf.live first₀ (Fin.val (pick q₀)))
local notation "target₁" => (Wharf.target first₀)
local notation "src₁" => (Bottom.fromBook (a,Fin.val q₀) z₀ (Fin.val (pick q₀)))
local notation "deck₁" => (Docked x V s (Fold.bot q₀+1) (pick q₀) src₁
   Z dock₀ (credit a p q₀ (pick q₀)))

variable (skiff : Skiff a p q₀ s V E code t₀ pick z₀ Z Y₀ Q seed)
    (hears : ∀ i v, Chamber.content x E s (fun i => ξ i.val) seed false i v →
      Torch.Hears p Ψ q₀ false L₂ i v)
    (trial : Future p q 0 Ψ B' L₂)
local notation "new₁" => (Ramp.refill p q (Prod.fst code) t₀ 0 E seed)


local notation "alias₁" => (cargo E seed)
local notation "key₁" => (Splice.mark first₀)
local notation "table₁" => (Mix.armShelf (Chamber.Cell.packet seed))
local notation "aud₁" => (Splice.audience (Fold.book x,Fin.val q₀))
local notation "tests₁" => (Mix.Relabel.tests aud₁ table₁ key₁ L₀)
variable {e₁ : Fin N → F} {M₀ : Mix.Shelf}
    (far : Mix.Away P (Mix.armShelf seed.packet))
    (index₀ : Mix.Indexed M₀ P)
    (join₀ : Mix.Indexed (Mix.union M₀ (Mix.armShelf seed.packet)) (P ⊔ cargo E seed))
    (source : Q ≤ P)
    (old : Mix.Covers (Wedge.Form.val (matrixForm alt)) P P G)

variable (ready₀ : Welcome p q s Ψ ξ Y₀ P Q code z₀ L₀)

open Weave
theorem direct_zero :
    Moor.current s uid₀ T₀ 0 ≤ Station.direct s uid₀ (T₀ 0).chart (T₀ 0) := by
  rintro c i v (h | ⟨m,rfl⟩)
  · exact Or.inl h
  rw [saved_zero] at m
  refine Or.inr ⟨m,?_⟩
  have z : ∃ i₀, Weave.Last (Station.Node.list ∘ T₀) c 0 i₀ i := ⟨0,.inl ⟨rfl,m⟩⟩
  have t : z.choose = 0 := z.choose_spec.elim And.left
    (fun w => (Nat.not_lt_zero _ w.1).elim)
  rw [Weave.archive,dite_eq_left z,t]
  rfl

include skiff in
theorem seed_sub (h : ∀ (i : Fin N) c, Beam.want s c i → P c (ξ i.val) (Y₀ i)) :
    Chamber.content x E s uid₀ seed ≤ P ⊔ alias₁ := by
  rintro c i v (⟨j,m,rfl,w,rfl⟩|f)
  · left
    change P c (ξ j.val) (seed.row E j)
    rw [physical_row skiff m]
    exact h _ _ w
  exact Or.inr f

include skiff in
theorem copies (h : ∀ (i : Fin N) c, Beam.want s c i → P c (ξ i.val) (Y₀ i)) :
    Moor.current s uid₀ (fun _ => new₁) 0 ≤ P ⊔ alias₁ :=
  direct_zero.trans (seed_sub skiff h)

include first skiff clean ready₀
include r₁' dye c tip₁ in
theorem source_hears (i : Fin seed.data.n) :
    Torch.Hears p Ψ q₀ false L₀ (live₁ i.val) (seed.arm E i) := by
  apply heard_for clean ready₀
  · rw [Chamber.Cell.arm,Function.comp_apply,skiff.source.lev]
    exact skiff.source.arms _ _ (.inl rfl)
  obtain ⟨θ,g⟩ := skiff.source.card
  rw [← tip₁] at g
  change ∃ v, hearing p q₀ Ψ Q L₀ false (Wharf.live first₀ (pick q₀).val i.val) v
  rw [← tip₁]
  exact Bottom.center_supplied (p₀:=aim₀) r₁' dye c
    (ready₀.raw q₀ first.sub) (fun a f h =>
      ready₀.sides q₀ first.sub a f (h.trans_eq first.sub.2.1.symm)) g
    (fun a f => lower_only first f) i

include r₁' dye inc walk worth in
theorem first_hears (h : alias₁ false i e₁) :
    Torch.Hears p Ψ q₀ false tests₁ i e₁ := by
  have e := inc (Fold.bot q₀) (Nat.zero_le _) (Fold.hub p q₀)
    (Fold.wide (Fold.depth p q₀) le_rfl)
  obtain ⟨U,H,u,D,R,y,h',P,T,z₁,q₁,v₁,_,_⟩ := walk.step _ (Nat.zero_le _) ⟨_,e⟩
  have y₁ := v₁.same (Fold.in_core.mp (Fold.bottom p q₀))
  have c : Bottom p q₀ A job f pay V T z₁ q₁ (R.ofAxis (Fold.hub p q₀)) :=
    ⟨v₁,y₁,by rw [y₁];exact e⟩
  obtain ⟨j,_,t⟩ := Bottom.elect r₁' c (worth q₀)
  apply tests_arm skiff h
  obtain ⟨j,rfl,_,rfl⟩ := requested skiff.ready h
  rw [exposed_mark skiff]
  exact source_hears (r₁':=r₁') dye c t clean first skiff ready₀ j

end NR15.Flag.Aux.Vessel
