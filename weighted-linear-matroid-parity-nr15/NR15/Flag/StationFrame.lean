import NR15.Flag.ReplayTrial
import NR15.Flag.TorchHear
import NR15.Flag.LaceWhite
import NR15.Flag.LaceGlass
import NR15.Flag.LaceLoad
/-! A chronological stage. Only the event and sparse numerical
instructions will be read by the evaluator. The mathematical faces,
recipient predicates and old and new evaluations certify replay. -/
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


structure Node (F : Type) (N : ℕ) where
  chart : Beam.Surface F N
  list : Bundle.Packet
  arms : Mem (Fin N → F)
  base : ℕ

structure Stroke (F : Type) (N : ℕ) where
  entry : Entry F
  start : Beam.Surface F N
  pivot : Fin N
  effort : Bool → ℕ
  active : Bool → Set ℕ
  side : Mix.Reg F N
  links : ℕ → Fin N → Prop
  pair : ℕ → Lace.Item F → Fin N → Fin N → F → F → Prop
  demand : ℕ

def named (e : Stroke F N) := e.entry.2.2.1

structure Ready (s : Fin N → ℤ) (A : Node F N) : Prop where
  color : Beam.Colored s A.chart
  dark : ∀ i ∈ support A.list true, solid s 1 (A.arms i)
  low : ∀ i ∈ support A.list false, i < A.base

structure Inputs (s : Fin N → ℤ) (e : Stroke F N) (Y : Node F N)
    (c back : Bool) (U : Set ℕ) (φ : Dual F (Fin N → F)) (G : Mem F) : Prop where
  pin : named e ∉ U
  heard : G (named e) = φ (e.start.atRow e.pivot)
  fixed : ∀ i v, e.side c i v → i ∉ U ∧ G i = φ v
  outside : ∀ i a, e.links i a → i ∉ U
  hub : ∀ i a, e.links i a → Beam.want s c a → G i = φ (e.start.atRow a)
  fresh : back = false → c = false → ∀ i item a b l r, e.pair i item a b l r →
    G i = φ (l • Y.chart.atRow b - r • Y.chart.atRow a)

structure Step (s : Fin N → ℤ) (uid : Fin N → ℕ) (X : Node F N)
    (e : Stroke F N) (Y : Node F N) : Prop where
  nested : X.chart.Agrees e.start
  colored : Beam.Colored s e.start
  phase : Beam.Phase uid e.start Y.chart e.entry e.pivot
  output : Ready s Y
  up : X.base ≤ Y.base
  law : ∀ c, Rotor.Law (Pulse.reel e.entry.1 c) X.list Y.list c X.base (e.effort c)
  permanent : support X.list true ∩ support Y.list false ⊆ support Y.list true
  side : Mix.dark s e.side
  existsAt : ∀ i a, e.links i a → a ∈ e.start.dom
  fresh : ∀ i item a b l r, e.pair i item a b l r →
    a ∈ e.start.dom \ X.chart.dom ∧ b ∈ e.start.dom \ X.chart.dom ∧
    ∃ (f : Mem ℕ) (w : Pale.Batch.Fix F),
      item = Lace.pair f e.entry w ∧ f w.2.1 = uid a ∧ f w.2.2 = uid b ∧
      w.1.1 = l ∧ w.1.2 = r
  acts : ∀ (d : Mem (Pulse.Event F)) t, d t = e.entry.1 → ∀ c back U l,
    e.active c ⊆ U → e.demand ≤ l →
    ∀ φ G, Inputs s e Y c back U φ G →
    Lace.Works d t l back c X.list Y.list (φ ∘ X.arms) (φ ∘ Y.arms) (e.active c) U G

end NR15.Flag.Aux.Station

