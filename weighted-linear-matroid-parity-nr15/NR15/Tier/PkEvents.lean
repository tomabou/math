import NR15.Tier.PjSuffix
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


def leader (u : Supply F) (j : ℕ) := pivot u (beginAt u j)

section
variable (h : Plan n u) (g : Positive n u)
include h g

theorem same_pivot (b : beginAt u j.val ≤ t) (e : t ≤ finish u j.val) :
    pivot u t = leader u j.val := by
  let w : Fin u.1.2.1 := ⟨t,e.trans_lt (limit j)⟩
  have z : home u w = j := unique ⟨b,e⟩
  have p : home u (lower j) = j := (schedule h g).beginAt j
  exact held g h.width (z.trans p.symm)

theorem leader_active (j : Fin (ends u).1) (i : Fin n) (v : leader u j.val = i.val) :
    enter u j.val i.val = beginAt u j.val := by
  let t := beginAt u j.val
  obtain ⟨a,p,q⟩ := (g.valid t ((nonempty j).trans_lt (limit j))).2
  have e : a = i := Fin.ext (q.symm.trans v)
  subst a
  have b := entrance g h.width j i
  exact le_antisymm ((b.2.2 _ le_rfl (nonempty j)).mp p) b.1

theorem end_label (j : Fin (ends u).1) (i : Fin n)
    (b : beginAt u j.val ≤ t) (e : t ≤ finish u j.val+1) :
    mark u t i = if enter u j.val i.val < t then leader u j.val
      else mark u (beginAt u j.val) i := by
  induction t,b using Nat.le_induction with
  | base => rw [ite_eq_right (not_lt.mpr (entrance g h.width j i).1)]
  | succ t b ih =>
    have a : t ≤ finish u j.val := by omega
    have r := (entrance g h.width j i).2.2 t b a
    rw [mark,h.next,same_pivot h g b a]
    change (if active u t i.val then leader u j.val else mark u t i) = _
    rw [ih (by omega)]
    by_cases q : active u t i.val = true
    · rw [ite_eq_left q,ite_eq_left (Nat.lt_succ_of_le (r.mp q))]
    have s : t < enter u j.val i.val := lt_of_not_ge (mt r.mpr q)
    rw [ite_eq_right q,ite_eq_right s.not_gt,ite_eq_right (not_lt.mpr s)]

theorem end_price (j : Fin (ends u).1) (i : Fin n)
    (b : beginAt u j.val ≤ t) (e : t ≤ finish u j.val+1) :
    payline u t i = if leader u j.val = i.val then
      payline u (beginAt u j.val) i + delta u j.val i.val t
    else payline u (beginAt u j.val) i - delta u j.val i.val t := by
  induction t,b using Nat.le_induction with
  | base => rw [delta_zero g h.width,add_zero,sub_zero,ite_self]
  | succ t b ih =>
    have a : t ≤ finish u j.val := by omega
    have p : i.val < u.1.1 := i.isLt.trans_eq h.width.symm
    conv_lhs => unfold payline;rw [run_next];dsimp only [put,prices];rw [tab_in _ _ p]
    rw [same_pivot h g b a,delta_step g h.width i b a]
    change (if active u t i.val then if leader u j.val = i.val then
      payline u t i + time u t else payline u t i - time u t else payline u t i) = _
    rw [ih (by omega)]
    split_ifs <;> omega

theorem end_pointer (j : Fin (ends u).1) (i : Fin n)
    (b : beginAt u j.val ≤ t) (e : t ≤ finish u j.val+1) :
    slot u t i = if leader u j.val = i.val ∧ beginAt u j.val < t then (true,t-1,0)
      else slot u (beginAt u j.val) i := by
  induction t,b using Nat.le_induction with
  | base => rw [ite_eq_right (by omega)]
  | succ t b ih =>
    have a : t ≤ finish u j.val := by omega
    conv_lhs => unfold slot;rw [run_next];dsimp only [put];rw [same_pivot h g b a]
    by_cases p : leader u j.val = i.val
    · rw [ite_eq_left ⟨p,by omega⟩,p,store_same]
      rfl
    rw [store_other _ _ (Ne.symm p),ite_eq_right (not_and_of_not_left _ p)]
    exact (ih (by omega)).trans (ite_eq_right (not_and_of_not_left _ p))

theorem leader_fee (j : Fin (ends u).1) (i : Fin n)
    (p : leader u j.val = i.val)
    (b : beginAt u j.val ≤ t) (e : t ≤ finish u j.val+1) :
    payline u t i =
      payline u (beginAt u j.val) i + (stampAt u t - stampAt u (beginAt u j.val)) := by
  rw [end_price h g j i b e,ite_eq_left p,delta,leader_active h g j i p,min_eq_right b]

end

theorem slot_age (h : Plan n u) {p : ℕ} (e : slot u t i = (true,p,0)) : p < t := by
  induction t with
  | zero =>
    rw [slot,run_zero,start] at e
    simp only [tab_in _ _ (show i.val < u.1.1 from i.isLt.trans_eq h.width.symm)] at e
    cases e
  | succ t ih =>
    rw [slot,run_next] at e
    dsimp only [put] at e
    by_cases y : i.val = pivot u t
    · rw [y,store_same] at e
      have z := congrArg (fun p : Pointer => p.2.1) e
      change t = p at z
      omega
    rw [store_other _ _ y] at e
    exact Nat.lt_succ_of_lt (ih e)

end Segments
end Fast
end NR53.Recovery.Mid.Fir
