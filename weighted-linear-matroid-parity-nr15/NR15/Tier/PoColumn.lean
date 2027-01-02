import NR15.Tier.PnCard
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir
open Contacts Finset
open NR53.Branched Rescan.Period Rescan.Period.Partition Phys Wedge Wedge.Recover
open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested
open Matrix Skew
open scoped Classical
variable {n : ℕ} {F : Type} [Field F] [DecidableEq F]
  {α : Structure (Fin n)}
  {π f σ : Fin n → ℤ} {root pin ρ : Fin n → Fin n}
  {s : Fin n → Bool} {r : Bool}
  {P : FamilyOut F (Fin n)}
  {A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)}
  {A : Form F (Fin n → F)} {i j : Fin n}

namespace Fast
variable {u : Supply F} {k l t p : ℕ} {a b : Fin n}
  {w x y z : Fin u.1.2.1}

open NR53.Postorder Split.Pages Split.Pages.Compressed
open Phys.Bands
variable {c d : Fin k} {I : Type*} {T : I → ℝ}

namespace Segments
variable {r₀ : Fin (ends u).1}

open Phys.Reader.Collect.Balance
variable {M : Mem (Front.Pile F)} {j : Fin (ends u).1} {i : Fin n}

variable {h : Plan n u} {g : Positive n u} {rack : Rack F}

namespace Stage
variable (x : Stage F)

def target (i : ℕ) :=
  x.r.2.1 i - x.r.2.1 x.head + x.atTime (x.entered i) + x.atTime x.base

def spot (i : ℕ) := crossing (x.length,x.atTime,x.target i)
def indices := tab 0 x.width x.spot

def gift (i t : ℕ) :=
  fieldAt x.raw (x.1.1.1.2 i) i t (x.1.2 (x.2.1+1) i +
    (x.atTime (x.last+1)-x.atTime (t+1)))

def makeValues (a : Mem ℕ) : Strip F :=
  ((x.width,x.length),a,fun _ => 0,tab 0 x.width (fun i => x.gift i (a i)),fun _ => 0)

def vector (t : ℕ) := store (launch (x.makeValues x.indices) t) x.head 1

end Stage

namespace Certified
variable (v : Certified h g (beginAt u j.val) rack)
include v

theorem spot_eq (o : Covers u j w) (i : Fin n) (r : active u w.val i.val = true)
    (p : leader u j.val ≠ i.val) :
    (stage u M j rack).spot i.val = w.val ↔
      (run u w.val).2.1 (pivot u w.val) = payline u w.val i := by
  obtain ⟨a,_,e⟩ := (g.valid _ ((nonempty j).trans_lt (limit j))).2
  have eq : leader u j.val = a.val := e
  rw [Stage.spot,same_pivot h g o.1 o.2,Stage.target,at_enter h,at_base,at_head,eq]
  let T := stampAt u (enter u j.val i.val)
  change crossing (u.1.2.1,clock (hints u),rack.2.1 i.val - rack.2.1 a.val +
    T + stampAt u (beginAt u j.val)) = w.val ↔ payline u w.val a = _
  have u₁ := o.2.trans (Nat.le_succ _)
  have a₁ := (entrance g h.width j i).2.2 _ o.1 o.2 |>.mp r
  rw [hit g w.isLt,v.prices,v.prices,leader_fee h g j a eq o.1 u₁,
    end_price h g j i o.1 u₁,ite_eq_right p,delta,min_eq_right a₁]
  unfold T
  omega

theorem col (m : Uses n u.1.2 M) (d : Shaped n u w.val) (o : Covers u j w)
    (i : Fin n) (f : i ∈ field n u w) :
    (stage u M j rack).vector w.val i.val = column u w.val (run u w.val) i.val := by
  let x := stage u M j rack
  have b : i.val < u.1.1 := i.isLt.trans_eq h.width.symm
  have p : x.head = pivot u w.val := (at_head j).trans (same_pivot h g o.1 o.2).symm
  have r := (mem_filter.mp f).2
  change x.vector w.val i.val = _
  rw [Stage.vector,column,tab_in _ _ b]
  by_cases e : leader u j.val = i.val
  · rw [show x.head = _ from (at_head j).trans e,store_same,
      (d i).1 ((same_pivot h g o.1 o.2).trans e),
      (same_pivot h g o.1 o.2).trans e,ite_eq_left rfl]
  rw [store_other _ _ (show i.val ≠ x.head from
      fun z => e ((at_head j (rack:=rack) (M:=M)).symm.trans z.symm))]
  rw [launch_read (r:=x.makeValues x.indices) (show i.val < x.width from b) w.isLt]
  change (if x.indices i.val = w.val then tab 0 x.width (fun l => x.gift l (x.indices l)) i.val
      else if x.indices i.val < w.val then 0 else 0) = _
  have u₀ : i.val < x.width := b
  rw [tab_in _ _ u₀,Stage.indices,tab_in _ _ u₀,ite_self]
  have a : x.spot i.val = w.val ↔ _ := v.spot_eq o i r e
  unfold payline at a
  by_cases q : x.spot i.val = w.val
  · rw [ite_eq_left q,q,ite_eq_left (a.mp q),Stage.gift,
      show x.last = _ from at_last j]
    change fieldAt (skin u) (M i.val) i.val w.val ((detail (state u M)).2 (j.val+1) i.val +
      (stampAt u (finish u j.val+1) - stampAt u (w.val+1))) = _
    rw [suffix_read g h.width i j o.1 o.2 r]
    exact Fir.read m w.isLt d i
  rw [ite_eq_right q,ite_eq_right (mt a.mpr q)]

end Certified
end Segments
end Fast
end NR53.Recovery.Mid.Fir
