import NR15.Stairs.Guided

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Stairs


open NR53 NR15.Tenure
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n p k i j u v x y s t l r : ℕ}
  {c e : Mem ℕ}

open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Deferred.Nested.Cycle
open NR53.Wedge.Recover NR53.Branched NR53.Branched.UpperFile
open NR15.Root NR15.Root.Cargo NR15.Flag.Lobby
variable [NeZero n] {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {h : Pitch} {g f z y₀ : Part F n} {φ ψ : Fin n ≃ Fin n}
  {a b d : Fin n → Fin n → Prop}
  {P : Parent F I n k a} {Q : Parent F I n k b} {R : Parent F I n k d}

open NR15.Root.Mid NR15.Root.Pivot NR53.Wedge.Spin.Deferred.Nested.Cut.Chime
variable {k₀ : ℕ} {O : Parent F J n k₀ a}
  {base : I → ℕ} {stub : TagBase F} {active : Mem Bool} {flags : Mem ℕ}
  {book₀ : Binder F} {D₀ : J → Act F n} {m : ℕ} {old hot cold : Part F n}

variable {deck deck' : Deck F} {m₀ : Maps}

open NR53.Wedge.Spin.Deferred.Nested.Cut
variable {M : Set (Fin n)} {δ : Fin n → Bool} {c₀ d₀ : Upper (Fin n)}
  {U : Finset ℕ} {ρ : Fin n → Fin n} {μ : Replace.Packet F}

variable {M₀ : ℕ}

def focus (h : Pitch) (i : ℕ) (z : Shelf F) : Lens F :=
  ((z.width,(h.height i,1),h.N*(h.far i),z.cut),z.old,z.board.2.1)
def scale (h : Pitch) (i : ℕ) := Slice.sort h.N h.H (h.near i)

def Chosen (h : Pitch) (i : ℕ) (g : Part F n) (c₀ : Upper (Fin n)) (U : Finset ℕ) :=
  Lens.Ready (focus h i g.z) (scale h i) c₀ g.shape U g.owner g.fees g.endFee g.offer g.op

theorem reference (v : Part.Prepared g h.N h.H h.a h.b M₀) :
    (focus h i g.z).selected (scale h i) n = Rule h i g.bits g.shape.hidden := by
  have t : Lens.tone (focus h i g.z) n = g.bits := v.tray.tint
  funext L
  unfold Lens.selected
  rw [t]
  simp only [Rule,focus,Lens.protectedRows,v.ok.virtual]
  rfl

theorem chosen_rule (v : Part.Prepared g h.N h.H h.a h.b M₀) (z : Chosen h i g c₀ U) :
    Choice (Rule h i g.bits g.shape.hidden) (h.height i,1) 0 c₀ g.shape U := by
  have q := z.freeze
  rw [reference v] at q
  exact q

theorem choose (v : Part.Prepared g h.N h.H h.a h.b M₀)
    (x : Spacious (h.height i,1) g.shape)
    (d : Deep (Rule h i g.bits g.shape.hidden) g.shape) :
    ∃ c₀ U, Chosen h i g c₀ U := by
  obtain ⟨c',W,q⟩ := Choice.exists_split d Rule.up x (.inl Nat.zero_lt_one) 0
  refine ⟨c',W,v.ok.width,?_,v.ok.length,v.tray.strong.ripe,?_⟩
  · rw [show (focus h i g.z).tone n = g.bits from v.tray.tint]
    exact v.ok.tape
  rw [reference v]
  exact q


end NR15.Stairs
