import GMP.Rotate.Renew
import GMP.NearCost.Balance

/-!
# One successful action fixes the next physical page

The page depends on the new pivot sequence and current tour.
Its construction is independent of which rows survive the action.
-/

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

noncomputable def coefficient := Dated.prepare_spec.choose_spec.choose
noncomputable def exponent := Dated.prepare_spec.choose_spec.choose_spec.choose
noncomputable def atlasFactor := Dated.prepare_spec.choose_spec.choose_spec.choose_spec.choose

def history (cap : ℕ) (l : Sheet h F) :=
  Tracks.bank (Press.wall k cap true) (Tracks.span n) l.ledger.time

noncomputable def prepCost (F : Thick.Device W Data) (n k cap : ℕ) :=
  Dated.charge F n k cap coefficient exponent atlasFactor

structure Changed (b : Place h F ask c cap) (l l' : Sheet h F)
    (roll : Press.Roll W) (ids : Array ℕ) : Prop where
  ready : (b.fresh l roll ids).1 =
    (l'.atlas,(Tree.capacity n m,k,l'.ledger.time),b.tools,h.thinOrigin b.point,
      b.today l',l'.quick,l'.roll)
  debit : (l.post ids).2 + (b.fresh l roll ids).2 + history cap l' ≤
    Press.width k cap true * Tracks.cost (Time.width n) + prepCost F n k cap + history cap l

private theorem paying {a b c d e f : ℕ} (h : a+c ≤ d+f) (g : b ≤ e) :
    a+b+c ≤ d+e+f := by omega

theorem Place.Good.motion (ok : b.Good B l) (free : B.days < cap)
    (Y₀ : (B.view true).Day Z)
    (reg : b.printer.online b.kit true ask c (B.next Y₀)
      (l.route.arrive B.days Z (B.next Y₀)) roll)
    (ed : Tour.Edits (2*m+n) B.activeAt (B.next Y₀).activeAt ids)
    (bound : ids.size ≤ 4*Printer.multiple B true*(2*k+1)) :
    ∃ l', b.Good (B.next Y₀) l' ∧ l'.route = l.route.arrive B.days Z (B.next Y₀) ∧
      Changed b l l' roll ids := by
  obtain ⟨ℓ',future,step⟩ := ok.deck.born b.base.size b.capacity free Y₀ reg ed bound
  obtain ⟨_,snap,_,pay⟩ := ok.deck.commit Y₀ b.base.size b.capacity free step future
    ok.seen ed bound
  have small : ℓ'.time ≤ cap := future.flight.time.trans_le future.limit
  have time : ℓ'.time = l.ledger.time+1 := by
    rw [future.flight.time,ok.flight.time]
    rfl
  have run := @Exists.choose_spec _ _ Dated.prepare_spec.choose_spec.choose_spec.choose_spec
  obtain ⟨q,z,s',placed,primed,good,first,reader,paid⟩ :=
    run (P:=b.point) b.base.size b.prepared b.accurate b.known future.flight reg snap small
  let l' : Sheet h F := ⟨l.route.arrive B.days Z (B.next Y₀),ℓ',roll,z,s',q⟩
  refine ⟨l',⟨future.flight,reg,?_,future.limit,primed,good,_,reader⟩,rfl,?_,?_⟩
  · dsimp only [l']
    rw [first]
    exact snap
  · unfold Place.fresh
    rw [← time]
    exact placed
  unfold Place.fresh
  rw [← time]
  exact paying pay paid

end GMP.Epoch
