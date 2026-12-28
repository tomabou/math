import GMP.Rotate.Ledger
import GMP.Room.Install

/-! # A single registry across all the late search days -/

namespace GMP.Epoch

open GMP.Search GMP.Search.Ordered.Input UMP.HI
open GMP.Panels GMP.Cost GMP.Reduction.ArrayCode GMP.Outer GMP.Queries
open GMP.Shell.Meta GMP.Panels.FrozenChart GMP.Near.Fixed
open GMP.Direct
open GMP.Hues.Private (Desk)
open GMP.Tour.History (Data)
open GMP.Near.Engine (Batch)
open GMP.Panels.FrozenChart.Printer (resultAt wordAt)

variable {n m k c d j C₁ C₂ C₃ : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {W V X Y : Type} {ask : Shelf.Get W}
  {F : Thick.Device W Data} {B : h.Bag} {u : Front (Row n m)}
  {cap : ℕ} {g : Row n m → Bool} {roll : Press.Roll W} {ids : Array ℕ}
  {p : Page F} {e : Space F}
  {α : Duo (Space F)} {st : α.Active} {x₁ x₂ : Batch 4} {o : Stock α x₁ x₂}
  {b : Place h F ask c cap} {l l' : Sheet h F}
  {Z : Commit.Positions (Row n m)} {Y₀ : (B.view true).Day Z}
  {rate fund : ℕ} {lk : Link b α x₁ x₂ rate}
  {req : Near.Tier.Request} {box : Desk} {x : Direct.Stamp.Store}

attribute [local irreducible] FrozenChart.pack FrozenChart.charts Press.send Tracks.commit
  Dated.prepare

namespace Link

variable {b₀ : Place h F ask c (Capped.cap n k)}
    (lk₀ : Link b₀ α x₁ x₂ rate) (o : Stock α x₁ x₂) (start : b₀.Good h.emptyBag l)

noncomputable def registry : h.RegistryPlan true (α.machine (α.writer ask)).dispatch where
  X := Sheet h F
  valid := b₀.Good
  start := l
  ready := start
  catalog := lk₀.book o
  movePrice := 0
  tariff := 7 * price α x₁ x₂ rate (Capped.cap n k) + 80
  level := fun _ _ _ => rfl
  rate := fun _ _ _ => le_rfl
  moves := by
    intro B x ok _ free Z Y paired
    obtain ⟨z,new,arrive,move⟩ := ok.next free Y paired
    refine ⟨z,new,rfl,?_⟩
    intro u bits lo _ _
    exact ⟨(ledger (lk:=lk₀) (o:=o) Y ok free paired new arrive move lo bits).moves⟩

theorem offers :
    ∀ B i, (lk₀.registry o start).valid B i → B.Bounded true →
      Dispatch.Supports (α.machine (α.writer ask)).dispatch (B.view true).virtual
        ((lk₀.registry o start).catalog B i) := by
  intro B i ok _
  exact lk₀.supports o (reserve b₀ α x₁ x₂ B i) (α.writer ask) ok

theorem probe (w : W) (pay : Direct.singleCost (Capped.cap n k)+Console.extra ≤ d) :
    (lk₀.registry o start).ProbeLaw (Console.consult W α.fields.entry)
      (h.stems b₀.library a.rows b₀.point w) b₀.store d := by
  intro B i ok _ u _ _
  exact lk₀.probes o (reserve b₀ α x₁ x₂ B i) (α.writer ask) ok u pay w

end Link

end GMP.Epoch
