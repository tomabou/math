import NR15.Tier.PhChrono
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

variable {h : Plan n u} {g : Positive n u}
namespace Segments
variable {r₀ : Fin (ends u).1}


abbrev Sweep := ℕ × Mem ℤ × ℤ

def trigger (x : Sweep) (t : ℕ) : Bool :=
  if t < x.1 then decide (x.2.2 ≤ x.2.1 t + x.2.1 t) else true

def crossing (x : Sweep) :=
  let t := Bisect.boundary (trigger x) x.1
  if x.2.2 = x.2.1 t + x.2.1 t then t else x.1

theorem hit (g : Positive n u) (v : t < u.1.2.1) (m : ℤ) :
    crossing (u.1.2.1,clock (hints u),m) = t ↔ m = stampAt u t + stampAt u t := by
  let x : Sweep := (u.1.2.1,clock (hints u),m)
  constructor
  · change (if m = stampAt u (Bisect.boundary (trigger x) u.1.2.1) +
        stampAt u (Bisect.boundary (trigger x) u.1.2.1) then Bisect.boundary (trigger x) u.1.2.1 else u.1.2.1) = t → _
    split
    · next e =>
      intro b
      exact e.trans (congrArg (fun r => stampAt u r + stampAt u r) b)
    omega
  intro b
  have e (k : ℕ) : trigger x k = true ↔ t ≤ k := by
    change (if k < u.1.2.1 then decide (m ≤ stampAt u k + stampAt u k) else true) = true ↔ _
    by_cases h : k < u.1.2.1
    · rw [ite_eq_left h,decide_eq_true_iff]
      rcases lt_trichotomy t k with a | rfl | a
      · have := monotone g h.le a
        omega
      · omega
      have := monotone g v.le a
      omega
    rw [ite_eq_right h]
    exact iff_of_true rfl (by omega)
  have y := at_first v.le e
  change (if m = stampAt u (Bisect.boundary (trigger x) u.1.2.1) +
      stampAt u (Bisect.boundary (trigger x) u.1.2.1) then Bisect.boundary (trigger x) u.1.2.1 else u.1.2.1) = t
  rw [y,ite_eq_left b]

variable {M : Mem (Front.Pile F)}

abbrev Map (F : Type) := Opaque F × Ids × Mem ℤ × Grid ℕ

def prepare (x : Opaque F) : Map F :=
  (x,ends x.1,clock (hints x.1),
    tab (fun _ => 0) (ends x.1).1 (fun c => tab 0 x.1.1.1 (firstAt (hints x.1,ends x.1) c)))

def state (u : Supply F) (M : Mem (Front.Pile F)) : Map F := prepare (skin u,M)

theorem ends_state (u : Supply F) (M : Mem (Front.Pile F)) :
    (state u M).2.1 = ends u := ends_skin u

theorem first_read (v : u.1.1 = n) (c : Fin (ends u).1) (i : Fin n) :
    (state u M).2.2.2 c.val i.val = enter u c.val i.val := by
  unfold state prepare
  dsimp only
  rw [ends_skin]
  change tab (fun _ => 0) (ends u).1 (fun c => tab 0 u.1.1 (firstAt (hints u,ends u) c)) c.val i.val = _
  rw [tab_in _ _ c.isLt,tab_in _ _ (i.isLt.trans_eq v.symm)]
  rfl

def spentIn (x : Map F) (c i : ℕ) : ℤ :=
  x.2.2.1 (x.2.1.2 c + 1) - x.2.2.1 (x.2.2.2 c i)

theorem spent_state (v : u.1.1 = n) (c : Fin (ends u).1) (i : Fin n) :
    spentIn (state u M) c.val i.val =
      stampAt u (finish u c.val+1) - stampAt u (enter u c.val i.val) := by
  rw [spentIn,first_read v c i,ends_state]
  rfl

def totalStep (x : Map F) (j : ℕ) (b : Grid ℤ) :=
  let c := x.2.1.1 - (j+1)
  store b c (tab 0 x.1.1.1.1 fun i => b (c+1) i + spentIn x c i)

def totals (x : Map F) := scan (fun _ _ => 0) (totalStep x)

abbrev Detailed (F : Type) := Map F × Grid ℤ
def detail (x : Map F) : Detailed F := (x,totals x x.2.1.1)

end Segments
end Fast
end NR53.Recovery.Mid.Fir
