import NR15.Flag.GaugeBatch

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

theorem tracks_press (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (h₀ : Tracks A J S (z,x,v) D₀) (c : Masks u K T) (e : Tight A w L J S K T) :
    let Y := sheet r p z v l u x
    Tracks A K T (z,(press Y).1,v) (renew Y D₀) := by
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
  have p₀ := (h₀.recorded rfl g.names).peeled b g tw
  exact (p₀.pivot (b.peeled g tw).1 c e).tracks rfl (g.names.restrict e.sub)

theorem tracks_result (h : Tracks A J S (convert (Restart.refresh (receive Y₀ out))) D₀) :
    Tracks A J S (result Y₀ out).1 D₀ := by
  change Tracks A J S (convert (refolded (copy (receive Y₀ out)) out.2.2.1)) D₀
  rw [refolded_eq]
  exact h.patch _

theorem Entered.tracks [NeZero n] (b : Entered Y₀ B₀ a A c L J V l)
    (issuer : Issuer F) (g : Solves solver) (h : Recorded A J a B₀.start D₀) :
    Tracks A J S (result Y₀ (B₀.done solver)).1 (B₀.revise solver l.1 D₀) := by
  obtain ⟨_,_,t,_⟩ := b.marked
  obtain ⟨f,e,_⟩ := b.point.seat
  apply tracks_result
  exact (t.recorded issuer g h).locate (X:=receive Y₀ (B₀.done solver)) (t.finished issuer g).holds e

theorem start_names (b : Entered Y₀ B₀ a A c L J V l) : Branched.Names a B₀.input.1 := by
  obtain ⟨_,_,t,_⟩ := b.marked
  exact t.holds.names

end NR53.Branched.Rescan.Renew.Feed
