import NR15.Flag.VesselUpdate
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

local notation "end₀" => (Ramp.refill p q (Prod.fst code) t₀ (n+1) E W₁)
local notation "A₁" => (store T₀ (n+1) end₀)
local notation "D₁" => (store D₀ n D)
local notation "X₁" => (store X₀ (n+1) W₁)
local notation "publish₀" => (Chamber.card ((a,(Fin.val q₀)),(Chamber.Cell.packet W₁)))
local notation "H₁" => (store H (Fin.val q₀) publish₀)
local notation "tag₁" => (Prod.fst (Prod.snd (Prod.fst (Prod.fst u))))
local notation "G₁" => (Prod.snd (Prod.fst u))

local notation "chart₀" => ((Ridge.index x,σ,τ,code) : Sail.Chart F)
local notation "agenda₀" => ((chart₀,a,z₀,ξ,Level.count x) : Sail.Agenda F)
local notation "survey₀" => ((agenda₀,Sail.plan (Ridge.index x,q.val)) : Sail.Survey F)

local notation "header₀" => (head survey₀ (lists x a) (S*h) l)

local notation "job₀" => ((header₀,live H B L₀ (X₀ n),w₀) : State F)
local notation "run₀" => (((n,1,G),job₀) : Task F)
local notation "fee₀" => (Chamber.due δ (Prod.fst code) R h S L p q₀)
local notation "rate₀" => (Ramp.cash δ (Prod.fst code) R h S L p q (Ramp.law D₁) n 1)
local notation "new₀" => (save (run₀,u))
local notation "uid₀" => (fun i : Fin N => ξ i.val)
local notation "list₀" => (Sail.listing survey₀)


/- A retained stage can refresh its trial table while leaving the allocated
tags in place. There is no assumption about an unoccupied suffix of labels. -/
section
include v g piece prior small ρ means off retain
variable (jump : EqualIn (T₀ n) (Chamber.node x E W₀))
    (dye : Paint x s)
    {clock₀ : ℕ} (age : Clock p t₀ clock₀)
include jump dye age
theorem restored (stays : u.1.1.2.1 = B)
    (reading : d = false → inventory (note u.2 n) = H) :
    Position C A r₁' pay s V ξ code t₀ pick E Ψ q B' cut z₀ Z L₂ seed
      J l (n+1) A₁ D₁ X₁ H₁ B G₁ new₀.2.2 ∧
    new₀ = (header₀,live H₁ B G₁ W₁,new₀.2.2) ∧
    size (run₀,u) rate₀ ∧ fee₀ ≤ rate₀ := by
  obtain ⟨page₁,k₁,e⟩ := piece.issued
  obtain ⟨m,_,r,p'⟩ := advance (σ:=σ) (τ:=τ) (code:=code) (G:=G)
    (st:=live H B L₀ (X₀ n)) (z₀:=z₀)
    r₁' g means age v.course e jump piece.result.toRim piece.chain piece.opened dye ρ.key
  have t := move g v piece prior small ρ means off retain jump reading
    (by rw [stays];exact fun _ _ => rfl) m rfl
  rw [stays] at t
  refine ⟨t,Prod.ext rfl (Prod.ext ?_ rfl),r,p'⟩
  rw [publication g e,stays]
  rfl

end

include g r₀ in
theorem protected_at (e : Untouched run₀ u)
    {p₂ : Page F} (d₀ : Chamber.Done s uid₀ E V job f p q₀ code.1 J l W₀ W₁
      D p₂ B k Ψ d u.1) : Outside p q₀ d ξ W₁ L₀ u.1.2 := by
  intro i m a
  refine e i ?_ (by rw [d₀.writes];exact a)
  have h : Fold.Names (postIds run₀) (Ridge.finalArea p q₀ d) := (charges r₀ g).1
  change i ∉ Tile.names (Mix.applyIds ξ (postIds run₀))
  rw [Mix.applyIds_mem h (uid:=uid₀) (fun _ _ => rfl)]
  exact fun ⟨i,u,w⟩ => m i u w

end NR15.Flag.Aux.Vessel

