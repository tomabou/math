import NR15.Flag.RampLeaf
import NR15.Flag.RampRackPay
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ramp
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR15.Root NR15.Tier Station Station.Menu
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m M n t i j k l h r o e L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x}
    {q q₀ q₁ : Fold.Slot x}
    {s : Fin N → ℤ} {uid : Fin N → ℕ} {E : Pullback F N}
    {U : Type} {Y : Publication F N (Fin m)} {τ : Reprice.Task U N} {f : Fin m → U}
    {A : Matrix (Fin N) (Fin N) F} {pay : Fin m → ℤ} {alt : NR53.Skew.Alt A}
    {a b : Chamber.Cell F N m} {V : Page F} {D : Stroke F N}
    {B C : Station.Node F N}

variable {T₀ : ℕ → Station.Node F N} {D₀ : ℕ → Stroke F N}
    {W : Mem (Page F)}

open Ridge
variable {X Y₀ : Debt.Rule} {α β M₀ : ℕ}
    {T T' : Tape F} {T₁ : ℕ → Station.Node F N} {D₁ : ℕ → Stroke F N}
    {δ : ℝ}

variable {a₀ a₁ b₀ b₁ ξ ξ₁ : Mix.Shelf} {H P Q : Mix.Reg F N}
    {G : Grid F} {B₀ : Mix.Form F N}

variable {D₂ : ℕ → Stroke F N} {T₂ : ℕ → Station.Node F N}
    {T'' : Tape F} {u : ℕ}
    (z : Chamber.Means δ p K R h S L J l)

namespace Bridge
variable {A₀ : Type} {a₁' : Rack.ListAt} {c : Bool}
    {ι : Type} {w : ι → ℝ} {d : ℝ}

abbrev Book (F : Type) := Tape F × Mix.Shelf × Mix.Shelf
abbrev Index := Rack.ListAt × ℕ × ℕ
abbrev Request (F : Type) := Cascade.Call F × Index × Book F

def right (a : Request F) : Rack.Span :=
  (a.2.1.1,a.1.1+a.1.2.1/2,a.1.2.1-a.1.2.1/2)
def left (a : Request F) :=
  query a.2.2.1 a.2.2.2.1 a.1.1 (a.1.2.1/2) a.2.1.2.1 false a.2.1.2.2
def job (a : Request F) : Single F :=
  (left a,(Rack.unionAt (right a),Mix.union a.2.2.2.1 a.2.2.2.2),a.1.2.2)

structure Draft (δ : ℝ) (a : Request F) (G : Grid F) (d : ℝ) : Prop where
  one : 1 ≤ d
  probes : ∀ c, (Mix.tally (Rack.batch (right a) c):ℝ) ≤ d
  rows : ∀ c, ((Mix.get a.2.2.2.1 c).1:ℝ) ≤ d
  arms : ∀ c, ((Mix.get a.2.2.2.2 c).1:ℝ) ≤ d
  fee : oneCost δ (job a) d
  output : once (job a) = G

def move (view : A₀ → Index × Book F) (δ : ℝ) : Cascade.Update F A₀ :=
  fun w G d => Draft δ (w.1,view w.2) G d

theorem paid_draft (a : 0 < δ) : Bill F (Draft (F:=F) δ) := by
  apply Bill.uniform
  intro I x y T e
  have b : Budget T := fun i => (e i).one
  have j := (Fixed.var (F:=F)).paid x b
  have h := (show Fixed F (right (F:=F)) by circuit).paid x b
  have q := h.seq (Rack.paid (F:=F) b (fun i => (e i).probes))
  have u := j.snd.snd.snd.seq (Mix.union_paid (F:=F) b (fun i => (e i).rows) (fun i => (e i).arms))
  have t : Paid F x (fun i => job (x i)) T :=
    ((show Fixed F (left (F:=F)) by circuit).paid x b).pair ((q.pair u).pair j.fst.snd.snd)
  exact (t.seq (paid_once a (fun i => (e i).fee))).congr fun i => (e i).output

theorem paid {view : A₀ → Index × Book F} (v : Fixed F view) (a : 0 < δ) :
    Bill F (move view δ) := by
  apply Bill.uniform
  intro I x y T e
  exact ((Fixed.var.fst.pair (Fixed.var.snd.seq v)).paid x (fun i =>
    (Draft.one (e i)))).seq ((paid_draft a).paid e)
end Bridge
end NR15.Flag.Aux.Ramp
