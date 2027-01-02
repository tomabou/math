import NR15.Line.Origin

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


open Run.Flow Atlas
variable {B : ℕ} {chan : Channel F Z} {conf : Source.Params} {z z' : Z}
  {p q o : Atlas R V A} {root : ℕ} {r₀ r₁ : Reply F} {L W : List (Action F)}
  {act₀ : Action F} {x₁ x₂ : Head F} {pair : Duo F}
variable {T : Caps} {C : Cut V R A}
variable {mn mx k' i' j' : ℕ} {rows : Rows} {d₀ : Heap} {ref₀ ref₁ : Ref F}
  {v₀ : Vector F} {μ : Span} {sens : Sensor F X} {base : X}

open Back
namespace Line
variable {M : Model R V A} {D₀ D₁ D₂ : Level M} {o₁ o₂ : Atlas R V A}
  {s₀ s₁ : Front.State F X} {f₀ f₁ f₂ : Film F}

variable {a₀ a₁ a₂ : Log F}
variable {box : Station D₀ Z Y} {u₀ u₁ u₂ : Y}

/-- One block. The bottom and top endpoints specify the interfaces
toward earlier (P) and later positions. The column loads in this
structure are the proven semantic values of actual batch requests. -/
structure Zone (d : Level M) (X : Type) where
  top : Level M
  ordered : d.cut ≤ top.cut
  room : d.start + M.tickets ≤ top.start
  cfg : Settings F X
  height : cfg.tall = M.conf.1.1
  scale : cfg.amt = M.scale
  low : cfg.low = d.cut
  high : cfg.high = top.cut
  offset : cfg.baseId = d.start
  read : Shape F
  cols : ∀ i ∈ V, d.cut ≤ i → i < top.cut → Data (read i) (A i)
  speed : 0 < cfg.speed
  energy : ∀ β, ((side cfg.total β).1 / cfg.speed) * M.scale ≤ M.energy β

variable {J : Zone D₀ X} {g : Front.Book R V A sens}
namespace Zone
def block (J : Zone D₀ X) := pane R D₀.cut J.top.cut
def fee (J : Zone D₀ X) (i : ℕ) := (side J.cfg.tile (M.ink i)).1 + 1 + M.scale
def on (J : Zone D₀ X) (i : ℕ) := D₀.cut ≤ i ∧ i < J.top.cut
instance (J : Zone D₀ X) (i : ℕ) : Decidable (J.on i) := by unfold on;infer_instance

theorem serial (J : Zone D₀ X) : Back.serial J.cfg i = D₀.key i := by
  rw [Back.serial,J.low,J.offset];rfl

theorem interval (J : Zone D₀ X) (y : D₀.cut ≤ i) (l : i < M.tickets) :
    D₀.start ≤ D₀.key i ∧ D₀.key i < J.top.start := by
  rw [Level.extra y]
  exact ⟨Nat.le_add_right ..,(Nat.add_lt_add_left l _).trans_le J.room⟩

theorem gap (J : Zone D₀ X) : D₀.start ≤ J.top.start :=
  (Nat.le_add_right ..).trans J.room

def fill (J : Zone D₀ X) (x : Film F) : Vector F :=
  if idOf x < D₀.cut then empty F else if lazy x then J.read (idOf x) else data x
def head (J : Zone D₀ X) (x : Film F) := D₀.token (idOf x) (J.fill x)
end Zone

structure Match (J : Zone D₀ X) (g : Front.Book R V A sens) : Prop where
  shape : Matches g J.cfg
  ready : Ready g
  ink : g.ink = M.ink
  hue : g.hue = M.hue
  col : g.color = M.ink
  tag : ∀ i ∈ g.domain, g.tag i = J.top.key i
  old : g.old = M.old
  size : g.count = M.tickets

namespace Match
variable (mat : Match J g)
include mat

theorem lo : g.lo = D₀.cut := mat.shape.lo.symm.trans J.low
theorem hi : g.hi = J.top.cut := mat.shape.hi.symm.trans J.high
theorem scale : g.amt = M.scale := mat.shape.rate.symm.trans J.scale
theorem zone : g.zone = J.block := by rw [Front.Book.zone,mat.lo,mat.hi];rfl
theorem coin (i : ℕ) : Front.coin g i = J.fee i := by
  unfold Front.coin Front.Book.weight Front.Book.panel Zone.fee Settings.tile
  rw [mat.shape.mode,mat.scale,mat.ink];omega
theorem bound (m : i ∈ g.domain) : i < M.tickets := mat.size ▸ g.bound _ m
theorem number (m : i ∈ g.domain) : g.tag i < M.names := by
  rw [mat.tag _ m];exact J.top.lt (mat.bound m)
theorem paint (m : i ∈ g.domain) : Only R M.hue (g.val i) (M.ink i) := by
  rw [← mat.hue,← mat.ink];exact g.mono _ m
theorem oldKey (m : i ∈ g.domain) (h : i < D₀.cut) : g.tag i = D₀.key i := by
  rw [mat.tag _ m,Level.real (h.trans_le J.ordered),Level.real h]
theorem width (i : ℕ) : J.cfg.width (dormant (g.file i).1) = g.weight i := by
  unfold Settings.width Settings.part Settings.tile;rw [mat.shape.mode];rfl
end Match

end Line
end NR15.WP
