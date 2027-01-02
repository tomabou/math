import NR15.Flag.StationUnit
import NR15.Flag.StationTrace
/-! A trial is an ordinary unit interval with a simple set of
explicitly supplied aliases and all-column observations. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Station
open NR53 NR15.Run NR15.Flag.Numerical Finset Module
open NR15.Flag.Ordered Bundle Crossing Weave Sluice
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
    {i j k l n m o p t r h K L u M : ℕ} {δ T : ℝ}
    {ι : Type}
    {s : Fin N → ℤ} {uid : Fin N → ℕ}
    {c back : Bool}

variable {B C : Node F N} {e : Stroke F N}
    {x : Lace.Source F} {Ψ : ℕ → Dual F (Fin N → F)} {Q : Mix.Reg F N}
local notation "job₀" => (Prod.fst (Prod.fst x))
local notation "depth₀" => (depth job₀)
local notation "c₀" => (Prod.fst (Prod.snd (Prod.fst x)))
local notation "max₀" => (Prod.snd (Prod.snd (Prod.fst x)))
local notation "col₀" => (cols job₀)
local notation "row₀" => (rows job₀)
local notation "bound₀" => (cap job₀)
local notation "from₀" => (Lace.startAt 0 x)
local notation "to₀" => (Lace.stopAt 0 x)

variable {row col : Ids} {rec₀ : Lace.Recipe F} {G : Grid F}
local notation "A₁" => (endpoints B C)
local notation "D₁" => (once e)
local notation "fill₁" => (Beam.fill (Stroke.start ∘ D₁) (Node.chart (A₁ 1)) 1)
local notation "reg₁" => (fun t => Mix.localReg s uid (fill₁ t) (Node.list ∘ A₁) (Node.arms ∘ A₁) t)


abbrev Job (F : Type) := (Sluice.Entry F × ℕ × ℕ) ×
  (Ids × Ids) × Lace.Recipe F × Grid F

def ask (u : Job F) : Lace.Source F :=
  (((u.2.1,((1,fun _ => u.1.1),u.1.2.1,false),u.2.2.2),false,u.1.2.2),u.2.2.1)

def update (u : Job F) := Lace.finalGrid (ask u)

theorem fixed_ask : Fixed F (@ask F) := by
  let x := Fixed.var (F:=F) (X:=Job F)
  exact ((x.snd.fst.pair ((((Fixed.num 1).pair x.fst.fst.empty).pair
    (x.fst.snd.fst.pair (Fixed.bit false))).pair x.snd.snd.snd)).pair
    ((Fixed.bit false).pair x.fst.snd.snd)).pair x.snd.snd.fst

theorem paid_update {U : ι → Job F} {t : ι → ℝ} (q : 0 < δ)
    (ok : ∀ i, Mix.internal δ (ask (U i)) (t i)) :
    Paid F U (update ∘ U) t := by
  choose d o n r u a b v h using fun i => (ok i).1
  have y : Budget t := fun i => (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (h i).adequate
  exact (fixed_ask.paid U y).seq (Lace.priced h q (fun i => (ok i).2))

local notation "ask₀" => (ask ((Stroke.entry e,h,l),(row,col),rec₀,G))

structure Given (s : Fin N → ℤ) (uid : Fin N → ℕ)
    (B : Node F N) (e : Stroke F N) (C : Node F N)
    (l : ℕ) (row : Ids) (rec₀ : Lace.Recipe F) : Prop where
  rows : Beam.Lists uid s false C.chart.dom row
  bound : e.demand ≤ l
  old : ∀ i ∈ support B.list false, i ∉ Tile.names rec₀.1 ∧ i ≠ named e
  left : ∀ i ∈ support B.list false, i ∉ Tile.names row
  right : ∀ i ∈ support C.list false, i ∉ Tile.names row
  pin : named e ∉ e.active false ∧ named e ∉ Tile.names rec₀.1
  side : ∀ i v, e.side false i v →
    i ∉ e.active false ∧ i ∉ Tile.names rec₀.1 ∧ i ≠ named e
  links : ∀ i a, e.links i a →
    i ∉ e.active false ∧ i ∈ Tile.names rec₀.1 ∧ rec₀.2 i = Lace.relayAt F (uid a)
  pairs : ∀ i item a b l r, e.pair i item a b l r →
    i ∈ Tile.names rec₀.1 ∧ rec₀.2 i = item

end NR15.Flag.Aux.Station

