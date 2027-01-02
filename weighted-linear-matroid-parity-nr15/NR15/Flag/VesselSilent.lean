import NR15.Flag.VesselLaunch
import NR15.Flag.RampRim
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

variable {x₀ : Task F} {v₀ : State F} {u : Gift F} {w : Parcel F}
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
local notation "chart₀" => ((Ridge.index x,σ,τ,code) : Sail.Chart F)
local notation "agenda₀" => ((chart₀,a,z₀,ξ,Level.count x) : Sail.Agenda F)
local notation "survey₀" => ((agenda₀,Sail.plan (Ridge.index x,q.val)) : Sail.Survey F)

local notation "header₀" => (head survey₀ (lists x a) (S*h) l)
local notation "read₀" => (((n,1,G),header₀,st,w₀) : Task F)
local notation "before₀" => ((H,B,L₀,Δ,j₀,r₁) : Status F)
local notation "pack₀" => (((n,1,G),header₀,before₀,w₀) : Task F)
local notation "aim₀" => (Sail.heading code p t₀ pick q₀)
local notation "ship₀" => (Sail.sailing a H aim₀ q₀)
local notation "layout₀" => (Torch.pairs a q₀)


variable {T₀ : ℕ → Station.Node F N} {D₀ : ℕ → Station.Stroke F N}
    {B' : Mem (Mix.Reg F N)} {W₀ W₁ : Chamber.Cell F N m}
    {D : Station.Stroke F N} {page : Page F}
    {Ψ : ℕ → Dual F (Fin N → F)} {clock₀ : ℕ}
    (means : Chamber.Means δ p K R h S L J l)
    (age : Ridge.Clock p t₀ clock₀)
    (state : Ramp.Recorded p q K J l n s ξ B' T₀ D₀ w₀)
    (e₀ : Chamber.Done s (fun i => ξ i.val) E V job f p q₀ K J l W₀ W₁ D page B k Ψ d u.1)
    (jump : Station.Menu.EqualIn (T₀ n) (Chamber.node x E W₀))
    (rim : Ramp.Rim p K t₀ q₀ d W₁ D)
    (chain : 0 < n → Station.Joined (Chamber.node x E W₀) (D₀ (n-1)) D)
    (opened : Foam.Adds s ξ (Chamber.node x E W₀).chart.dom D (B' n))
    (dye : Paint x s)
    (uniq : ∀ i : Fin N, ξ i.val = Zone.physical K i.val)

local notation "use₀" => ((read₀,u) : Parcel F)
local notation "old₀" => ((header₀,st,w₀) : State F)
local notation "new₀" => (save use₀)
local notation "end₁" => (Ramp.refill p q K t₀ (n+1) E W₁)
local notation "A₁" => (store T₀ (n+1) end₁)
local notation "D₁" => (store D₀ n D)
local notation "rate₀" => (Ramp.cash δ K R h S L p q (Ramp.law D₁) n 1)
local notation "fee₀" => (Chamber.due δ K R h S L p q₀)
local notation "kind₀" => (Ridge.finalArea p q₀ d)




/-- A receipt only rewrites trials on the physical seats of its own
slot and the names of the active packet. -/
def Untouched (v : Task F) (u : Gift F) :=
  ∀ i, i ∉ Tile.names (Mix.applyIds (keys v) (postIds v)) →
    i ∉ Crossing.support u.1.1.1.2.2 false →
      ∀ j, u.1.2 j i = (trials v) j i

theorem quiet {a : Hearth.Trial F} {i : ℕ}
    (x : i ∉ Tile.names (Mix.applyIds a.1.2.1 (Torch.seats a.1.1)))
    (y : i ∉ Crossing.support a.2.2.1.2.2 false) (j : ℕ) :
    (Hearth.sealOut a).2 j i = a.2.1 j i :=
  Sample.off (a:=Chamber.docket (Hearth.refresh a).1) x y

theorem nochange (e : launch C δ x₀ u y)
    (one : Torch.seats (sectionAt x₀).1 = Fold.core (Bottom.lists (place x₀)))
    (two : Torch.seats (sectionAt x₀).2 = Fold.body (Bottom.lists (place x₀))) :
    Untouched x₀ u := by
  intro i t k j
  unfold launch at e
  rw [postIds] at t
  split at e
  next h =>
    obtain ⟨_,_,_,_,rfl⟩ := e
    rw [ite_eq_left h,← two] at t
    exact quiet (a:=Hearth.applyWhite (bid x₀)) t k j
  next h =>
    obtain ⟨⟨a,r⟩,_,_,_,⟨⟨b,_,_,_,_,_,_,_,m⟩,_⟩,rfl⟩ := e
    rw [ite_eq_right h,← one] at t
    change a = Hearth.sealOut (Hearth.applyBlack (demand x₀) b) at m
    subst a
    exact quiet (a:=Hearth.applyBlack (demand x₀) b) t k j

include g r₀ in
theorem protected_step (e : launch C δ read₀ u y) :
    Untouched read₀ u := by
  apply nochange e
  · rw [line_eq r₀ g,place_eq g];rfl
  rw [line_eq r₀ g,place_eq g];rfl

include g r₀ in
theorem saved_trial (e : launch C δ read₀ u y)
    (f₀ : ∀ j ∈ kind₀, ξ j.val ≠ i)
    (l₀ : i ∉ Crossing.support u.1.1.1.2.2 false) (j : ℕ) :
    u.1.2 j i = (trials read₀) j i := by
  refine protected_step r₀ g e i ?_ l₀ j
  have h : Fold.Names (postIds read₀) kind₀ := by
    rw [ids_eq g]
    cases d
    · exact (r₀.more q₀).core
    exact (r₀.more q₀).body
  change i ∉ Tile.names (Mix.applyIds ξ (postIds read₀))
  rw [Mix.applyIds_mem h (uid:=fun i => ξ i.val) (fun _ _ => rfl)]
  exact fun ⟨i,u,w⟩ => f₀ i u w

end NR15.Flag.Aux.Vessel
