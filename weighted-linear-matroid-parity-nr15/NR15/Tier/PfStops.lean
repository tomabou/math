import NR15.Tier.PbRiver
import NR53.PageSparsePlan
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


def carrier (u : Supply F) : NR53.Postorder.Job F :=
  ((u.1.2.1,(u.1.1,u.1.2.2.1.2),u.1.2.2.2),u.2.2.2.1,u.2.1,u.2.2.2.2)

def ends (u : Supply F) := stops u.2.1 (carrier u)

def beginAt (u : Supply F) (j : ℕ) := prior (ends u) j
def finish (u : Supply F) (j : ℕ) := (ends u).2 j

namespace Segments
variable {j l : Fin (ends u).1}

theorem limit (j : Fin (ends u).1) : finish u j.val < u.1.2.1 :=
  (valid_end (x:=carrier u) (lit:=u.2.1) j.isLt).1

theorem nonempty (j : Fin (ends u).1) : beginAt u j.val ≤ finish u j.val :=
  before_end (x:=carrier u) (lit:=u.2.1) j.isLt

theorem last (u : Supply F) : beginAt u (ends u).1 = u.1.2.1 :=
  last_end u.2.1 (carrier u)

theorem next (u : Supply F) (l : ℕ) : beginAt u (l+1) = finish u l + 1 :=
  prior_succ _ _

theorem strict (a : j < l) : finish u j.val < finish u l.val :=
  strict_end (x:=carrier u) (lit:=u.2.1) a l.isLt

theorem first (a : j < l) : finish u j.val < beginAt u l.val := by
  have r : j.val ≤ l.val - 1 := by omega
  have b : beginAt u l.val = finish u (l.val-1)+1 := by
    have d : l.val-1+1 = l.val := by omega
    exact (congrArg (beginAt u) d.symm).trans (next _ _)
  rw [b]
  rcases r.eq_or_lt with e|e
  · rw [e];omega
  exact Nat.lt_succ_of_lt (strict (j:=j) (l:=⟨l.val-1,by omega⟩) e)

def Covers (u : Supply F) (j : Fin (ends u).1) (w : Fin u.1.2.1) :=
  beginAt u j.val ≤ w.val ∧ w.val ≤ finish u j.val

theorem found (w : Fin u.1.2.1) : ∃ j, Covers u j w := by
  suffices h : ∀ s ≤ (ends u).1, w.val < beginAt u s → ∃ j, Covers u j w by
    exact h _ le_rfl (by rw [last];exact w.isLt)
  intro s
  induction s with
  | zero =>
    intro _ v
    exact (Nat.not_lt_zero _ v).elim
  | succ s ih =>
    intro b h
    rw [next] at h
    by_cases v : w.val < beginAt u s
    · exact ih (by omega) v
    exact ⟨⟨s,b⟩,le_of_not_gt v,Nat.le_of_lt_succ h⟩

def home (u : Supply F) (w : Fin u.1.2.1) := (found (u:=u) w).choose

theorem covered (w : Fin u.1.2.1) : Covers u (home u w) w := (found (u:=u) w).choose_spec

theorem sorted (a : w ≤ x) (l₁ : Covers u j w) (l₂ : Covers u l x) : j ≤ l := by
  apply le_of_not_gt
  intro r
  exact (first r).not_ge ((l₁.1.trans a).trans l₂.2)

theorem unique (p : Covers u j w) : home u w = j :=
  (sorted le_rfl (covered _) p).antisymm (sorted le_rfl p (covered _))

def lower (j : Fin (ends u).1) : Fin u.1.2.1 := ⟨_,(nonempty j).trans_lt (limit j)⟩
def upper (j : Fin (ends u).1) : Fin u.1.2.1 := ⟨_,limit j⟩

theorem badge_eq (v : home u w = home u x) :
    keyAt u.2.1 (carrier u) w.val = keyAt u.2.1 (carrier u) x.val := by
  have p := covered (u:=u) w
  rw [v] at p
  have o := covered (u:=u) x
  exact (constant (x:=carrier u) (lit:=u.2.1) (home u x).isLt p.1 p.2).symm.trans
    (constant (x:=carrier u) (lit:=u.2.1) (home u x).isLt o.1 o.2)

theorem paid (a : I → Supply F) : Paid F a (fun i => ends (a i))
    (fun i => rowBill (carrier (a i)) (shade (a i).1.1 (a i)).card) := by
  have b := paid_stops (fun i => ((a i).2.1,carrier (a i)))
  have f : Fixed F (fun x : Supply F => (x.2.1,carrier x)) := by wireStep
  exact (f.paid a (fun _ => row_budget ..)).seq b

end Segments
end Fast
end NR53.Recovery.Mid.Fir
