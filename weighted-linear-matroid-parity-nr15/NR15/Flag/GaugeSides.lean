import NR15.Flag.GaugeEnter
import NR15.Flag.Turn

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Renew.Feed
open Finset Matrix Skew Skew.Hubs Wedge Front Phys Ordinary Phase
open Repair.Actual Repair.Actual.Forest
open Restart Refill Postorder Postorder.Split Substitute.Pool
open Contacts.Remap Phys.Uncut Phys.Uncut.Timeline.Track
open NR15.Chart
variable {F : Type} [Field F] [DecidableEq F] {r p h n : ℕ} {A : Mat F r p}
  {J K V : Selection p} {S T : Selection r} {w c : Fin p → ℤ} {L : Prices r h}
  {z : Depot F} {v : Addr} {l u : Answer} {x : Tableau F} {d₀ : Packing.IndexStack F}
  {old next : Mem Bool} {cap : ℕ} {Y₀ : Sheet F} {B₀ : Raise.Batch F} {a : Layout p S n}
  {issuer : Issuer F} {solver : Sparse.Input F → Sparse.Stage F}
  {out : Raise.Done F} {D₀ : NR15.Chart.Marks F}

theorem sides_press (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (o : Oriented J v x) (c : Masks u K T) (e : Tight A w L J S K T) :
    Oriented K v (press (sheet r p z v l u x)).1 := by
  obtain ⟨n,τ,C,s,h,g,_,m⟩ := a₀.shared
  obtain ⟨N,_,_,_,_,_,_,_,_,_,_,k⟩ := a₀.ready
  have e₀ := h.filed.length
  have e₁ := k.length
  subst n
  subst N
  let n := z.1.1.1.1.1
  have t : Quotes.Exact n (start z 0) x.2 := a₀.split
  obtain ⟨α,b,_⟩ := h.archive k m t
  have tw : Twin (layout τ) (shades n x) := m.axes.symm ▸ m.pair
  exact (o.normal z).exchange (b.peeled g tw).1 c e

theorem sides_result (h : Sides J (convert (Restart.refresh (receive Y₀ out)))) :
    Sides J (result Y₀ out).1 := fun i => h i

theorem Entered.sides (b : Entered Y₀ B₀ a A c L J V l)
    (solver : Sparse.Input F → Sparse.Stage F)
    (h : Oriented J (sent Y₀).1.loc B₀.start) :
    Sides J (result Y₀ (B₀.done solver)).1 := by
  obtain ⟨f,e,_⟩ := b.point.seat
  apply sides_result
  apply Locates.side (X:=receive Y₀ (B₀.done solver)) e
  exact h

end NR53.Branched.Rescan.Renew.Feed
