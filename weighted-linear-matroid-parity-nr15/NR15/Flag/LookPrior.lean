import NR15.Flag.LookOpen
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 5000
noncomputable section
namespace NR15.Flag.Lookahead
open NR53 NR53.Branched NR53.Branched.Refill NR53.Repair NR53.Repair.Actual
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open NR53.Wedge.Spin.Deferred.Nested
open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Deferred.Ledger.Columns
open NR53.Phys NR53.Phys.Bands NR53.Front
open NR15.Root NR15.Root.Weave NR15.Root.Slice NR15.Root.Tidy
open Matrix Finset Skew Module
open scoped Classical symmDiff
open NR15.Flag.Tail NR15.Marks NR15.Root.Solo.Relaunch
open NR15.Flag.Lobby NR53.Repair.Actual.Middle.Veil Pinnacle.Express
open NR15.Root.Mid NR15.Root.Tilt
open NR15.Root.Cargo NR53.Wedge.Spin.Deferred.Ledger.Masks
open NR53.Wedge.Spin.Deferred.Ledger.Masks.Palette
open NR53.Wedge.Recover Agenda
variable {F : Type} [Field F] [DecidableEq F] {n k l o N H b M : ℕ}
  {c d : Upper (Fin n)} {μ ν : Replace.Packet F}
  {i j : Fin n} {L Λ Ξ : Set (Fin n)} {gate gate₀ : Set (Fin n) → Prop}
  {x x' a : ℕ} {g u v : Part F n}
  {p r : ℕ} {S S₀ : Selection r} {sub : S ⊆ S₀}
  {t₀ : Reprice.Task (Ordinary.Name p S₀) n}
  {leg : Layout p S n} {J K X Z Y : Selection p}
  {z m y j' : Mem Bool} {e : Fin n ≃ Fin n}

variable [NeZero n] {V : Type} [Fintype V] [DecidableEq V] {rel : Fin n → Fin n → Prop}
    {P : Parent F V n o rel} {start : V → ℕ} {rates : ℕ → ℕ} {entries : V → Act F n}
    {stub : TagBase F} {active : Mem Bool} {flags : Mem ℕ}
    {log : Binder F} {mask : Mem Bool} {Δ : Finset (Fin n)}
    {X₀ X₁ : Grid F} {W : List (Fin n)} {t M₀ : ℕ}

/-- A valid signal on the old pairs, together with the time allowed for
each formerly visible axis after the transition. -/
structure Prior (N H k t : ℕ) (leg : Layout p S n) (v : Part F n)
    (X J Y : Selection p) (gate : Set (Fin n) → Prop) : Prop where
  stable : Stable X J Y
  visible : Visible leg v.shape X J
  down : ∀ L U, L ⊆ U → gate U → gate L
  free : ∀ L, gate L → Pinnacle.skip N H k v.bits v.shape L
  heard : v.Echo gate (axes leg X J)
  past : ∀ i ∈ axes leg X J, due n v.chart gate i ≤ t

variable {h : ℕ}

theorem Prior.restrict (s : Prior N H k t leg v X J Y gate) {S' : Selection r}
    (u : S' ⊆ S) : Prior N H k t (leg.restrict u) v X J Y gate :=
  ⟨s.stable,s.visible,s.down,s.free,s.heard,s.past⟩

theorem Prior.unrestrict {S' : Selection r} {u : S' ⊆ S}
    (s : Prior N H k t (leg.restrict u) v X J Y gate) : Prior N H k t leg v X J Y gate :=
  ⟨s.stable,s.visible,s.down,s.free,s.heard,s.past⟩

variable (ans : Shown P entries t g u v start log stub mask Δ X₀ X₁ W)
  (hot : Stowed g N H a b M)
  (cold : NR15.Root.Cargo.Reserve P start stub N H a b M₀ u active flags)
  (st : P.now g.shape g.owner g.fees (signs g.bits) log t entries)

include ans hot in
theorem Lit.prior (lit : Lit N H (x+1) leg g X J)
    (s : Space leg v.shape) (eq : Y = J ∆ Nested.project leg v.shape W)
    (w : Heard N H (x+1) P leg g v X J Δ)
    (low : Low N H x g.shape g.chart g.bits h) :
    Prior N H (x+1+2) (2*h) leg v X J Y (earlier N H (x+1) g.bits v.bits g.shape) := by
  have vis : Visible leg v.shape X J := by
    intro i q
    exact ⟨ans.zones ▸ (lit.visible q).1,mt (fun r => ans.lower_hidden r) (lit.visible q).2⟩
  refine ⟨(lit.stable ans s eq).1,vis,fun _ _ => earlier_down,
    fun _ => earlier_free ans.lower_hidden,?_,?_⟩
  · refine relay w (fun _ => ans.gate_open (fun _ b => b)) ?_
    intro L h i q
    exact ⟨fun y => y.resolve_right (fun z =>
      Set.disjoint_left.mp h.1.2 q (ans.colors.source i z)),.inl⟩
  exact fun i q => ans.earlier_low hot low (lit.visible q).2

include ans cold in
theorem Lit.advance (lit : Lit N H x leg g X J)
    (s : Space leg v.shape) (eq : Y = J ∆ Nested.project leg v.shape W)
    (w : Heard N H x P leg g v X J Δ)
    (huge : ∀ j, Disjoint (P.pieces j).zone u.shape.hidden →
      N*(x'+2) < Cut.mass (Slice.sort N H (x'+2)) u.bits (P.pieces j).zone)
    (r : x' ≤ x) :
    Lit N H x' leg v X Y := by
  refine ⟨(lit.stable ans s eq).2,relay w
    (ans.sweep cold.ready.tray.tint cold.covers huge r (fun _ h => h)) ?_⟩
  exact fun _ h i q => lit.agree ans s eq i (Set.disjoint_left.mp h.2 q)

end NR15.Flag.Lookahead

