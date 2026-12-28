import GMP.Rotate.Advance
import GMP.Queries.Posts.Moves

/-! # Paying each intermediate write out of the same initial credit -/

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

private theorem remaining {A B C D E i k price val r : ℕ}
    (room : k*price+B+C ≤ D) (save : A = E+D) (low : A ≤ val)
    (eq : r+i*price = val) (less : i < k) :
    price ≤ r ∧ r-price+(i+1)*price = val := by
  have le := Nat.mul_le_mul_right price less
  rw [Nat.succ_mul] at le
  rw [Nat.succ_mul]
  omega

theorem early_paid {i r : ℕ} (ok : b.Good B l) (free : B.days < cap)
    (paired : Commit.Corridor.Paired (k+1) Z) (lt : i < k)
    (valid : pending B l o lk u st) (bits : Array Bool)
    (eq : r + i*(b.fee+102) = assets B l o lk u st) :
    let z := (α.writer ask).run
      (α.during h ask Z l.roll st i,Commit.descriptor (h.book bits) Z i)
    ∃ j, Progress Y₀ l l' o lk u (i+1) z.1 j ∧ z.2+j ≤ r := by
  obtain ⟨no,bill⟩ := Printer.early Y₀ paired b.makes ok.localAt lt
  rw [Duo.early st ask h Z l.roll i bits no]
  have low : pot b α x₁ x₂ B ≤ assets B l o lk u st := by
    rw [assets,separates]
    exact Nat.le_add_left _ _
  have hlt := remaining (room b α x₁ x₂) (pot_declines free Y₀ b α x₁ x₂) low eq lt
  refine ⟨r-(b.fee+102),?_,?_⟩
  · rw [Progress,ite_eq_left (show i+1 ≤ k from lt)]
    exact ⟨st,valid,rfl,hlt.2⟩
  · exact (Nat.add_le_add_right (show (resultAt h ask Z l.roll i).2+2 ≤ b.fee+102
      from Nat.add_le_add_right bill 2) _).trans (Nat.add_sub_of_le hlt.1).le

namespace Link

noncomputable def book (lk : Link b α x₁ x₂ rate) (o : Stock α x₁ x₂)
    (B : h.Bag) (l : Sheet h F) :=
  lk.catalog o (reserve b α x₁ x₂ B l) (α.writer ask) B l

noncomputable def ledger (Y₀ : (B.view true).Day Z) (ok : b.Good B l) (free : B.days < cap)
    (paired : Commit.Corridor.Paired (k+1) Z) (new : b.Good (B.next Y₀) l')
    (arrive : l'.route = l.route.arrive B.days Z (B.next Y₀))
    (move : Advances b l l' Z) (lo : ((B.next Y₀).view true).initial.Refines u)
    (bits : Array Bool) :
    Posts.Ledger (lk.book o B l) (lk.book o (B.next Y₀) l') u (h.book bits) Z (k+1) 0 where
  paid := Progress Y₀ l l' o lk u
  fee := fun _ => 0
  amount := by simp
  beginAt z valid := by
    change pending B l o lk u z at valid
    obtain ⟨_,_,_,hot⟩ := id valid
    rw [Progress,ite_eq_left (Nat.zero_le _)]
    refine ⟨z,valid,(Duo.before (st:=z) hot.view Z).symm,?_⟩
    rw [Nat.zero_mul,Nat.add_zero]
    rfl
  endAt z r paid := by
    rw [Progress,ite_eq_right (by omega : ¬ k+1 ≤ k)] at paid
    exact paid
  step := by
    intro i hi z amount ready
    change let v := (α.writer ask).run (z,Commit.descriptor (h.book bits) Z i)
           ∃ j, Progress Y₀ l l' o lk u (i+1) v.1 j ∧ v.2+j ≤ amount+0
    rw [Progress,ite_eq_left (by omega : i ≤ k)] at ready
    obtain ⟨t,valid,rfl,eq⟩ := ready
    by_cases lt : i < k
    · exact early_paid (Y₀:=Y₀) (l':=l') ok free paired lt valid bits eq
    have same : i = k := by omega
    subst i
    obtain ⟨done,charge⟩ := final_paid ok free paired new arrive move lo valid bits
    refine ⟨_,?_,Nat.le_of_add_le_add_right (charge.trans_eq eq.symm)⟩
    rw [Progress,ite_eq_right (by omega : ¬ k+1 ≤ k)]
    exact ⟨done,le_rfl⟩

end Link

end GMP.Epoch
