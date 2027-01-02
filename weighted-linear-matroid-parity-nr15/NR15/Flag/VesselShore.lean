import NR15.Flag.VesselSkiff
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

include r₁' age dye outside walk broad dims high leaves first c tip₁ in
theorem shore :
    ∃ b, Skiff a p q₀ s V E code t₀ pick z₀ Z Y₀ Q b := by
  have h := before_origin (pick:=pick) age outside dims first
  have l := Bottom.supply (p₀:=aim₀) (l:=b') (n:=dock₀) (U₀:=z₀)
    r₁' dye leaves ((max_le dims high).trans (Sail.address_high p q₀ t₀ _))
    c walk broad h (.self _ _) (fun _ _ => rfl) le_rfl (fun _ _ _ => rfl)
    (fun _ f _ => lower_only first f)
  have e : Wharf.center aim₀ = Bottom.name b' := congrArg Fin.val tip₁.symm
  have a₁ : target₁ = Wharf.packet first₀ (Wharf.center aim₀) := by
    change (Deck.row (Wharf.cargo first₀) (Wharf.center aim₀)).2 = _
    rw [e]
    exact congrArg Prod.snd (Bottom.at_row (U₀:=z₀) (p₀:=aim₀) (n:=dock₀) r₁' c b')
  have w : ∃ W, deck₁ W E Y₀ Q live₁ := by
    rw [← tip₁]
    exact l
  obtain ⟨W,h⟩ := w
  exact make_skiff dims first h a₁

include r₁' age dye outside walk broad dims high leaves first inc worth in
theorem launched :
    ∃ b, Skiff a p q₀ s V E code t₀ pick z₀ Z Y₀ Q b := by
  have e := inc (Fold.bot q₀) (Nat.zero_le _) (Fold.hub p q₀)
    (Fold.wide (Fold.depth p q₀) le_rfl)
  obtain ⟨U,H,u,D,R,y,h,P,T,z₁,q₁,v₁,_,_⟩ := walk.step _ (Nat.zero_le _) ⟨_,e⟩
  have y₁ := v₁.same (Fold.in_core.mp (Fold.bottom p q₀))
  have c : Bottom p q₀ A job f pay V T z₁ q₁ (R.ofAxis (Fold.hub p q₀)) :=
    ⟨v₁,y₁,by rw [y₁];exact e⟩
  obtain ⟨j,_,t⟩ := Bottom.elect r₁' c (worth q₀)
  exact shore (r₁':=r₁') age dye outside walk broad dims high leaves c t first

end NR15.Flag.Aux.Vessel
