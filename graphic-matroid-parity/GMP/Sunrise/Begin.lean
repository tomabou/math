import GMP.Rotate.Registry
import GMP.Near.Stage.Phase

/-! # Charging both diagram builders and the first day -/

namespace GMP.Sunrise
open GMP.Epoch

open GMP.Search GMP.Search.Ordered.Input UMP.HI
open GMP.Panels GMP.Cost GMP.Reduction.ArrayCode GMP.Outer GMP.Queries
open GMP.Shell.Meta GMP.Panels.FrozenChart

variable {n m k c d j d₀ a₀ : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Trail.Library} {U : Plugs.Store}
  {W V X Y Z : Type} {prep : Shelf.ReadWords W} {ask : Shelf.Get W} {w : W}
  {v : Tour.History.Data} {cmd : Kernel.Params}
  {mode : Shelf.Mode} {D : Dispatch.Service V} {A : Room.Contact W V}

attribute [local irreducible] FrozenChart.pack
open GMP.Direct GMP.Near.Fixed
open GMP.Hues.Private (Desk)
open GMP.Tour.History (Data)
open GMP.Console (Focus)

variable {F : Thick.Device W Data} {B : h.Bag} {u v₁ : Front (Row n m)}
  {r y i : Row n m} {sel : ℕ} {ban : Classes.Ban}
  {q : Near.Atlas.Store} {P : Tour.Points} {M : Near.Markers.Table}
  {T : h.Itinerary} {ℓ : Tracks.Ledger G} {out : Axis.Tape} {cap : ℕ}
  {f : Bool} {g : Row n m → Bool}
variable {p p' : Page F} {g' : Row n m → Bool} {e : Space F}
open GMP.Near.Engine (Prompt Batch)
open GMP.Near.Pure (Values)
open GMP.Panels.Dispatch (Request)
variable {α : Duo (Space F)} {st : α.Active} {x₁ x₂ : Batch 4} {o : Stock α x₁ x₂}
  {H : Near.Short.Menu × Near.Short.Menu} {vals : Values} {q₁ : Near.Tier.Request}
variable {b : Place h F ask c cap} {l l' : Sheet h F}
  {Z₀ : Commit.Positions (Row n m)} {Y₀ : (B.view true).Day Z₀}

attribute [local irreducible] FrozenChart.charts
variable {rate fund : ℕ} {lk : Link b α x₁ x₂ rate}
variable {A₀ c₀ extra : ℕ}
attribute [local irreducible] Duo.launch Duo.activate

private theorem sum {a b d p r s v w x y q t z : ℕ}
    (press : a+b+d ≤ p) (boot : r+s ≤ v+1) (day : w+x ≤ s+y+q)
    (pad : y+q+10 ≤ z) :
    a+(r+w+1)+1 + (d+t*z+x+b) ≤ p+v+(t+1)*z+100 := by
  rw [Nat.succ_mul]
  omega

theorem prepaid (b : Place h F ask c cap) (α : Duo (Space F)) (x₁ x₂ : Batch 4)
    (time : l.ledger.time = 0) :
    Epoch.reserve b α x₁ x₂ h.emptyBag l = Press.advance cap k b.fee +
      cap * Epoch.allowance α x₁ x₂ n k cap c := by
  rw [Epoch.reserve,Epoch.history,time,Tracks.bank,Tour.History.no_credit,Nat.zero_add,
      Epoch.pot,show h.emptyBag.days = 0 by rfl,Nat.sub_zero,Epoch.budget,Nat.mul_add]
  rfl

theorem begin_spec (lk : Link b α x₁ x₂ rate) (start : b.Good h.emptyBag l)
    (time : l.ledger.time = 0)
    (page : Valid h (h.atStart true) (h.atStart true).keep (b.page l) e)
    {P q : ℕ} (paid : q + Direct.bank (h.atStart true) e.2.1.1 +
        Press.advance cap k b.fee ≤ P) :
    let x := α.launch ((item x₁,item x₂),e)
    let z := α.activate (0,x.1)
    ∃ o : Stock α x₁ x₂, pending h.emptyBag l o lk (h.atStart true) z.1 ∧
      q+(x.2+z.2+1)+1 + Epoch.assets h.emptyBag l o lk (h.atStart true) z.1 ≤
        P + beginFee α x₁ x₂ + (cap+1)*Epoch.allowance α x₁ x₂ n k cap c + 100 := by
  obtain ⟨fixed,o,cold,boot⟩ := lk.launch page.mem
  have ready := lk.opens (V:=zero) (u:=h.atStart true) (g:=(h.atStart true).keep) start
    (Near.Stage.first _ _ _ rfl) (Near.Stage.first _ _ _ rfl)
  rw [time] at ready
  obtain ⟨same,hot,day⟩ := cold.openDay ready
  have init : (h.emptyBag.view true).initial.Refines (h.atStart true) :=
    Front.Refines.refl _
  have live : Guard h.emptyBag (h.atStart true).keep :=
    fun _ yes => h.emptyBag.kept_at init yes
  refine ⟨o,⟨init,_,live,hot⟩,?_⟩
  have bank := congrArg (fun e : Space F => e.2.1.1) (same.trans fixed)
  rw [Epoch.assets,hot.charged,prepaid _ _ _ _ time,bank]
  exact sum paid boot day (by unfold Epoch.allowance; omega)

end GMP.Sunrise
