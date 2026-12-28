import GMP.Rotate.Voucher

/-! # Time and validity along the sequence of actual descriptors -/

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

noncomputable def assets (B : h.Bag) (l : Sheet h F) (o : Stock α x₁ x₂)
    (lk : Link b α x₁ x₂ rate) := balance l o lk (reserve b α x₁ x₂ B l)

def Progress (Y₀ : (B.view true).Day Z) (l l' : Sheet h F)
    (o : Stock α x₁ x₂) (lk : Link b α x₁ x₂ rate) (u : Front (Row n m))
    (i : ℕ) (z : α.Active) (r : ℕ) :=
  if i ≤ k then ∃ t : α.Active, pending B l o lk u t ∧ z = α.during h ask Z l.roll t i ∧
    r + i * (b.fee+102) = assets B l o lk u t
  else pending (B.next Y₀) l' o lk u z ∧ assets (B.next Y₀) l' o lk u z ≤ r

attribute [local irreducible] Duo.finish Duo.activate Duo.freeze successor

private theorem shift_fee {a b : ℕ} (price : a ≤ b+100) : a+2 ≤ b+102 := by omega

private theorem exact_fee {a b c d f g h i j k m : ℕ}
    (price : a ≤ b+c) (cost : d+f ≤ g+h) (room : k+(b+c+2)+h ≤ m)
    (pot : i = j+m) : a+(d+1)+1+(f+j)+k ≤ g+i := by omega

theorem final_paid (ok : b.Good B l) (free : B.days < cap)
    (paired : Commit.Corridor.Paired (k+1) Z) (new : b.Good (B.next Y₀) l')
    (arrive : l'.route = l.route.arrive B.days Z (B.next Y₀))
    (move : Advances b l l' Z) (lo : ((B.next Y₀).view true).initial.Refines u)
    (valid : pending B l o lk u st) (bits : Array Bool) :
    let z := (α.writer ask).run
      (α.during h ask Z l.roll st k,Commit.descriptor (h.book bits) Z k)
    pending (B.next Y₀) l' o lk u z.1 ∧
      z.2 + assets (B.next Y₀) l' o lk u z.1 + k*(b.fee+102) ≤ assets B l o lk u st := by
  obtain ⟨_,_,_,hot⟩ := valid
  obtain ⟨flag,_,_,_,bill⟩ := Printer.last Y₀ paired b.makes ok.localAt
  have fee := bill.trans (Nat.add_le_add_left (Charge.ship_le free c) _)
  have final : Changed b l l' (resultAt h ask Z l.roll k).1.1
      (resultAt h ask Z l.roll k).1.2.2 := move
  obtain ⟨done,pay⟩ := hot.finish ok new arrive lo final
  rw [Duo.last st ask h Z l.roll bits flag]
  refine ⟨done,?_⟩
  unfold assets
  rw [separates,separates]
  exact exact_fee fee pay (room b α x₁ x₂) (pot_declines free Y₀ b α x₁ x₂)

end GMP.Epoch
