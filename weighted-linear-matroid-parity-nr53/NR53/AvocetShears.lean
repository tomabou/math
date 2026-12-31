import NR53.AvocetSupport
import NR53.SiskinGather
import NR53.PloverAux

/-! A scalar zero test selects precisely the needed offsets. No full columns are compared or copied. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
open Phys.Uncut Phys.Reader.Collect Reserve.Borders
variable {ds : List Alarm.Record} {d₈ : Alarm.Record} {ρ₀ : Fin n → ℕ}
  {level₀ steps₀ dim₀ D₆ : ℕ} {base₀ : Mem ℕ} {T₀ : Finset ℕ}
  {v₇ : Continuation F} {al : Alert F} {x₀ : Cabinet F}
  {alerts : Mem (Alert F)} {p₀ : ScanPlan} {a₀ : Mem (Continuation F)}
open Reserve.Strand
variable {π₆ : Alarm.Plan} {r₁ s₁ : Mem F} {u₆ : Shears F}
  {v₈ : Continuation F} {b₅ : Reserve.Shelf} {z₆ : Finset (Fin n)}
open Pulse.Journal EchoCheck
variable {c₇ : PriceIndex} {p₇ : PriceClock} {ζ₇ : Held.Frame F} {σ₇ : Stream.Stamp}
  {I : Type*} {T : I → ℝ}
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
  {δ₈ : ℕ} {z₁ : Ids} {f₁ : Mem F}
open Phys.Uncut.Timeline.Track SparseKeys
variable {Y Z : Type} {d₉ : Ids} {θ : Finset ℕ} {χ : Fin n → Prop}
  {a₉ : X} {test₉ : X → ℕ → Bool} {read₉ : X → ℕ → Y}
  {zero₉ : Y} {fb₉ : Mem Y}
open Held.Online.Flex.Mass
variable {fine coarse : Fin n → Fin n} {l₁ l₂ p₁ p₂ : Mem ℕ} {c₁ : Fin n → F}
  {f₅ : Held.Offset F} {pr : Mem (Pile F)} {γ₁ : Filing} {j₉ : Mem ℕ}
  {φ₁ : X → ℕ → F}

def offsetGate (φ : X → ℕ → F) (a : Mem ℕ × X) (i : ℕ) := !decide (φ a.2 i = 0)
def offsetRead (φ : X → ℕ → F) (a : Mem ℕ × X) (i : ℕ) :=
  Uncut.pointer (i+1) (a.1 i+1) (φ a.2 i)

def offsetEdits (φ : X → ℕ → F) := packSites (0,0) (offsetGate φ) (offsetRead φ)

theorem offsetEdits_eq (g : Directions m coarse c₁ f₅)
    (b : ∀ i : Fin n, p₂ i.val = (coarse i).val)
    (h : ∀ i : Fin n, c₁ i ≠ 0 → occurs d₉ i.val)
    (v : ∀ i : Fin n, occurs d₉ i.val → φ₁ a₉ i.val = c₁ i) :
    let e := Timeline.Track.addresses (nonzeroAt (n+1) f₅)
    offsetEdits φ₁ ((n,d₉),p₂,a₉) = (e,contents (0,0) e f₅) := by
  refine packSites_exact (test₉:=offsetGate φ₁) (read₉:=offsetRead φ₁) (a₉:=(p₂,a₉))
    h ?_ (shifted_nonzero g) ?_
  · intro i r
    simp [offsetGate,v i r]
  intro i z
  simp [offsetRead,v i (h i z),b,g.entry]

theorem pay_offsetEdits (x : I → Stubs (Mem ℕ × X))
    (u : Fixed F (fun z : X × ℕ => φ₁ z.1 z.2))
    (h : Budget T) (l : ∀ i, (sortCost ((x i).1.1+1) (x i).1.2.1:ℝ) ≤ T i) :
    Paid F x (fun i => offsetEdits φ₁ (x i)) T := by
  have v := Fixed.var (F:=F) (X:=(Mem ℕ × X) × ℕ)
  have w := (v.fst.snd.pair v.snd).seq u
  have j := (v.fst.fst.get v.snd).inc (.num 1)
  exact paid_packSites (test₉:=offsetGate φ₁) (read₉:=offsetRead φ₁) x
    ((Fixed.num 0).pair (.lit 0)) w.isZero.neg
    ((Fixed.by_test w.isZero (v.snd.inc (.num 1)) j).pair w) h l

/-! Closing reads the negative current shear. Opening reads the released coefficient from the top of the appropriate stack. -/
def upCoeff (f : Mem F) (i : ℕ) := 0 - f i
def downCoeff (r : Mem (Pile F)) (i : ℕ) := (Pile.top (r i)).2.2.1

theorem offset_in (a : Filed w.guide.stage.pin γ₁) (q : ShearsFor w u₆)
    (g : Directions m w.guide.stage.pin (closing w) f₅) :
    let e := Timeline.Track.addresses (nonzeroAt (n+1) f₅)
    offsetEdits upCoeff ((n,u₆.2.1),γ₁.1,u₆.1) = (e,contents (0,0) e f₅) := by
  apply offsetEdits_eq g a.key
  · intro i h
    exact (q.2.has i).mpr (mem_filter.mpr ⟨mem_univ _,by simpa [closing] using h⟩)
  intro i _
  exact congrArg (fun a => 0 - a) (q.1 i)

theorem offset_out (a : Filed w.guide.stage.pin γ₁) (q : Releases w d₉)
    (u : ReadsCoeff w pr) (g : Directions m w.guide.stage.pin w.peel.coeff f₅) :
    let e := Timeline.Track.addresses (nonzeroAt (n+1) f₅)
    offsetEdits downCoeff ((n,d₉),γ₁.1,pr) = (e,contents (0,0) e f₅) := by
  apply offsetEdits_eq g a.key
  · exact fun i h => q.every i (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩))
  exact fun i h => u i (q.opens i h)

theorem fixed_upCoeff (F : Type) [Field F] [DecidableEq F] :
    Fixed F (fun z : Mem F × ℕ => upCoeff z.1 z.2) :=
  (Fixed.lit 0).sub (Fixed.left.get Fixed.right)

theorem fixed_downCoeff (F : Type) [Field F] [DecidableEq F] :
    Fixed F (fun z : Mem (Pile F) × ℕ => downCoeff z.1 z.2) :=
  (Front.top_cost (Fixed.left.get Fixed.right)).snd.snd.fst

end NR53.Front.Look.ScanEnv
