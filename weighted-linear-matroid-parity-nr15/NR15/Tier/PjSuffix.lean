import NR15.Tier.PiHit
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


def delta (u : Supply F) (c i t : ℕ) :=
  stampAt u t - stampAt u (min t (enter u c i))

section
variable (g : Positive n u) (e : u.1.1 = n)
include g e

theorem delta_zero (j : Fin (ends u).1) (i : Fin n) :
    delta u j.val i.val (beginAt u j.val) = 0 := by
  rw [delta,min_eq_left (entrance g e j i).1,sub_self]

theorem delta_last (j : Fin (ends u).1) (i : Fin n) :
    delta u j.val i.val (finish u j.val+1) = spentIn (state u M) j.val i.val := by
  rw [spent_state e j i,delta,min_eq_right (entrance g e j i).2.1]

theorem delta_step (i : Fin n) (b : beginAt u j.val ≤ t) (f : t ≤ finish u j.val) :
    delta u j.val i.val (t+1) = delta u j.val i.val t +
       (if active u t i.val then time u t else 0) := by
  rw [delta,delta]
  have a := (entrance g e j i).2.2 t b f
  by_cases z : active u t i.val = true
  · rw [min_eq_right ((a.mp z).trans (Nat.le_succ _)),min_eq_right (a.mp z),
      tick (f.trans_lt (limit j)),ite_eq_left z]
    omega
  have y := not_le.mp (mt a.mpr z)
  rw [min_eq_left y,min_eq_left y.le,ite_eq_right z,sub_self,sub_self,zero_add]

theorem suffix_prefix (j : Fin (ends u).1) (i : Fin n) (b : beginAt u j.val ≤ t)
    (f : t ≤ finish u j.val+1) :
    suffix u.1.2 i.val (beginAt u j.val) =
      suffix u.1.2 i.val t + delta u j.val i.val t := by
  induction t,b using Nat.le_induction with
  | base => rw [delta_zero g e j i, add_zero]
  | succ t b ih =>
    rw [ih (by omega),delta_step g e i b (by omega),suffix_succ u.1.2 i.val t]
    change (suffix u.1.2 i.val (t+1) + (if active u t i.val then time u t else 0)) + _ = _
    omega

theorem totals_read (d : p ≤ (ends u).1) (l : (ends u).1-p ≤ t) (b : t ≤ (ends u).1)
    (i : Fin n) :
    totals (state u M) p t i.val = suffix u.1.2 i.val (beginAt u t) := by
  induction p generalizing t with
  | zero =>
    have y : t = (ends u).1 := by omega
    rw [y,last,suffix_end]
    rfl
  | succ p ih =>
    let c : Fin (ends u).1 := ⟨(ends u).1-(p+1),by omega⟩
    have a : c.val+1 = (ends u).1-p := by
      change (ends u).1-(p+1)+1 = _
      omega
    change totalStep (state u M) p (totals (state u M) p) t i.val = _
    rw [totalStep,ends_state]
    change store (totals (state u M) p) c.val _ t i.val = _
    by_cases s : t = c.val
    · rw [s,store_same]
      change tab 0 u.1.1 _ i.val = _
      rw [tab_in _ _ (i.isLt.trans_eq e.symm)]
      change totals (state u M) p (c.val+1) i.val + spentIn (state u M) c.val i.val = _
      rw [ih (t:=c.val+1) (by omega) a.ge c.isLt,next,←delta_last g e c i]
      exact (suffix_prefix g e c i (t:=finish u c.val+1) ((nonempty c).trans (Nat.le_succ _)) le_rfl).symm
    rw [store_other _ _ s]
    exact ih (t:=t) (by omega) (by have h : c.val ≤ t := l;omega) b

theorem tail_read (c : Fin (ends u).1) (i : Fin n) :
    (detail (state u M)).2 (c.val+1) i.val =
      suffix u.1.2 i.val (finish u c.val+1) := by
  change totals (state u M) (state u M).2.1.1 (c.val+1) i.val = _
  rw [ends_state,totals_read g e le_rfl (by omega) c.isLt i,next]

theorem suffix_read (i : Fin n) (j : Fin (ends u).1)
    (b : beginAt u j.val ≤ t) (f : t ≤ finish u j.val)
    (a : active u t i.val = true) :
    (detail (state u M)).2 (j.val+1) i.val +
      (stampAt u (finish u j.val+1) - stampAt u (t+1)) =
      suffix u.1.2 i.val (t+1) := by
  have y := suffix_prefix g e j i (t:=t+1) (b.trans (Nat.le_succ _)) (by omega)
  rw [suffix_prefix g e j i (t:=finish u j.val+1) (by omega) le_rfl] at y
  have v := ((entrance g e j i).2.2 t b f).mp a
  rw [tail_read g e]
  rw [delta,delta,min_eq_right (by omega : enter u j.val i.val ≤ finish u j.val+1),
    min_eq_right (v.trans (Nat.le_succ _))] at y
  omega

end
end Segments
end Fast
end NR53.Recovery.Mid.Fir
