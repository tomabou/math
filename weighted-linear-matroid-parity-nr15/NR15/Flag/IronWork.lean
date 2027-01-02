import NR15.Flag.IronStroke
/-! Every exposed hub is served by an alias. Nonselected light
arms are never read during a black pass. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree NR15.Flag.Ordered
open NR15.Root NR53.Phys.Bands
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i j : Fin N}
  {K : Type} {τ : Reprice.Task K N}
  {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
  {Y : Publication F N L}
  {x : Cabinet F} {g : ℕ} {a : Node N}

variable {M : ℕ} {σ : Fin N → Fin M}
  {p' s' : Fin M → ℤ} {h' : Fin M → Pile F}
  {U' H' : Type} {D' : Skew.Family F (Fin M) U'} {R' : Hubs D' H'}
  {P' : H' → FamilyOut F (Fin M)}
  {L' : Type} [DecidableEq L']
  {z' : Layer R' p' s' h' P'} {q' : z'.Tops → Tagged F (Fin M) L'}
  {k' : H'} {T' : Set H'} {i' j' : Fin M}
  {K' : Type} {τ' : Reprice.Task K' M}
  {A' : Matrix (Fin M) (Fin M) F} {f' : L' → K'} {pay' : L' → ℤ}
  {Y' : Publication F M L'}
  {y : Cabinet F} {g' : ℕ}

open NR15.Flag.Ordered.TF
variable [Fintype L] [Fintype L'] [DecidableEq F]
    {d : ↥(NR15.Flag.Ordered.TF.Children z k) → Ledger F N L}
    {d' : ↥(NR15.Flag.Ordered.TF.Children z' k') → Ledger F M L'}
    {e : Cells d ≃ Cells d'}



variable [Fintype U] [Fintype U']

variable (r : Scene x A τ f pay Y g T z q k d)
    (r' : Scene y A' τ' f' pay' Y' g' T' z' q' k' d')

    {I : ChildrenAt z k ≃ ChildrenAt z' k'}
    {u : ChildrenAt z k}
    (a₀ : Relation z k z' k' σ I)


open Bundle NR15.Root.Flag
variable {J : Relay.Solver F}
    {addr : Cells d → ℕ}
    {K₀ : ChildrenAt z k → ℕ} {tag : L → ℕ}
    {n : ℕ} {X : Packet} {V : Roster.Sheet F} {μ : Mem ℕ} {A₀ : TagTree.Array}
    (c : Core J d u addr K₀ tag n X V μ A₀)


open NR15.Flag.Numerical
namespace Core.View
variable [Nonempty (Wing d u)] (b : View d u addr n V)

    {E : Pullback F N} {uid : Fin N → ℕ} {δ : Sluice.Entry F}
    {t₀ t₁ : ℤ}
    {a₁ : Mem F}
    {alt : Alt A} (h₀ : Tide x A τ f pay s Y alt E 0)
    (v₀ : Level.Sound N x)
    {W : Fin N → Fin N → F} {Z : ∀ l, Fin (d l).n → Fin N → F}
    (ws : ∀ l : ChildrenAt z k, Physical x s (g+1) (z.hubs.hub l.val) W)
    (arms : ∀ l : ChildrenAt z k, Under x (g+1) (z.hubs.hub l.val) s (d l) (Z l))
    (receipt : Core.Arrived q K₀ tag X μ A₀ b)

open Crossing
local notation "head₀" => (R.hub k)
local notation "pre₀" => (z.hubs.hub (Subtype.val u))
local notation "costs₀" => (Drain.before R p h head₀,Drain.before R p h pre₀,topPrice R p h k)
local notation "task₀" => (Bundle.delivery V n (Prod.fst (h (R.hub k))))
local notation "list₀" => (Bundle.issued task₀)
local notation "source₀" => (Flood.inputs d W Z)
local notation "raised₀" => (Shadow.Screen.grow source₀ (W head₀) (View.rev b))
local notation "area₀" => (Level.cell x g head₀)
local notation "center₀" => (Level.cell x (g+1) pre₀)
local notation "new₀" => (Flood.pump z k W)
local notation "height₀" => (Prod.fst (h (R.hub k)) : ℕ)
local notation "packet₀" => (View.result b)
local notation "at₀" => (Flood.atNode x E (g+1) pre₀ W t₀ (d u) (Z u) X n)
local notation "at₁" =>
  (Flood.atNode x E g head₀ new₀ t₁ packet₀ raised₀ list₀ (n+Ledger.n packet₀))

variable {D₀ : Mem (Pulse.Event F)} {O r₁ : ℕ} {back black : Bool}
    {S : Set ℕ} {G : Mem F} {φ : Dual F (Fin N → F)}
    (base : ∀ i, a₁ (addr i) = Shadow.Screen.read d (Flood.inputs d W Z) i)
    (triggered : δ.1 = trigger (Bundle.delivery V n (h (R.hub k)).1,
      (Drain.before R p h (R.hub k), Drain.before R p h (z.hubs.hub u.val),
        topPrice R p h k),a₁,δ.2.2.1) t₀)
    (link : E g = (E (g+1)).comp (Shadow.back z))
    (safe : ∀ i, δ.2.2.1 ≠ addr i)
local notation "event₀" => (heavyStroke x E g d u addr W Z t₀ δ V a₁ n)
local notation "mark₀" => (Prod.fst (Prod.snd (Prod.snd δ)))


variable (w : Station.Inputs s
    (heavyStroke x E g d u addr W Z t₀ δ V a₁ n)
    (Flood.atNode x E g (R.hub k) (Flood.pump z k W) t₁ b.result
      (Shadow.Screen.grow (Flood.inputs d W Z) (W (R.hub k)) b.rev)
      (Bundle.issued (Bundle.delivery V n (h (R.hub k)).1)) (n+b.result.n))
    black back S φ G)

include w
theorem materials :
    ∀ i : Cells d, i ∉ heavyArms d u → black = false ∨ charcoal d i = true →
      addr i ∉ S ∧ G (addr i) = φ (E (g+1) (source₀ i)) := by
  rintro ⟨l,_|i⟩ p h
  · have t : (event₀).links (addr (hubCell d l)) (z.hubs.hub l.val) := ⟨l,rfl,rfl⟩
    exact ⟨w.outside _ _ t,w.hub _ _ t (h.imp_right of_decide_eq_true)⟩
  have v : l ≠ u := by
    rintro rfl
    exact p (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  exact w.fixed (addr (armCell d l i)) (E (g+1) (Z l i))
    ⟨l,i,v,h.imp_right of_decide_eq_true,rfl,rfl⟩

omit w in
include c in
theorem under_limit {i : ℕ} (m : i ∈ pool X black) : i < n := by
  obtain ⟨j,v,_,rfl⟩ := mem_pool.mp m
  let y : Fin (d u).n := ⟨j,v.trans_eq c.prior.len⟩
  exact (named c y).trans_lt (c.limit _)

include r c ws arms receipt base triggered link safe
theorem heavy_acts (ev : D₀ O = δ.1)
    (f : (event₀).active black ⊆ S) (h : (event₀).demand ≤ r₁) :
    Lace.Works D₀ O r₁ back black X list₀ (φ ∘ (at₀).arms) (φ ∘ (at₁).arms)
      ((event₀).active black) S G := by
  have p := b.materials w
  have v := b.colored_load (back:=back) (Z₁:=W head₀) (E:=E (g+1)) (φ:=φ)
    r c (Flood.ready r ws arms) base h receipt (ev.trans triggered)
    (fun _ t => under_limit c t) f w.pin (fun i h l => (p i h l).1)
    safe ⟨w.heard,fun i h l => (p i h l).2⟩
  rw [← link] at v
  exact v

end Core.View
end NR15.Flag.Aux

