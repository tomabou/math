import WLMI.ThreadBits.RapidLeaves

/-! # Feeding both dictionaries to the mixed-price pass -/
noncomputable section
namespace WLMI.ThreadBits.RapidChecks
open WLMI.History WLMI.Rapid WLMI.Model WLMI.MM WLMI.Delay WLMI.Layer WLMI.Gauss
open WLMI.Twin (tree Value Link)
open WLMI.PivotBits.Near (Advance)
open SparseChecks (InFrame)
open Pending (historyFee)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K} {n r h l b a c N k j : ℕ}
    {J : Kit K r n N h k l} {A B : Mat K r n} {F : Shapes}

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open WLMI.PivotBits.Near (Stored Values)
open WLMI.Twin (vec same pair opt)
open Scanning (good_array good_empty good_real good_nat good_bit good_some shadow)
variable {m : ℕ} {w : K}
abbrev label (r n : ℕ) := vec (Fin r) (opt (same (A:=Fin n)))
abbrev names (r n : ℕ) := pair (label r n) (label r n)
abbrev prices (r : ℕ) := pair (Shape.wt r) (Shape.wt r)
abbrev dict (S : Link K K) (r n : ℕ) := record S r n (outer r) (inner r)
abbrev height (r : ℕ) := vec (Fin r) (same (A:=ℕ))
abbrev thin (S : Link K K) (r n : ℕ) :=
  pair (pair (dict S r n) (dict S r n))
    (pair (pair (names r n) (pair (prices r) (pair (height r) (height r)))) (height n))
abbrev packed (S : Link K K) (r n N l : ℕ) :=
  pair (pair (pair (prices r) (prices n)) (pair
    (pair (parts S r n (outer r)) (parts S r n (outer r))) (names r n)))
      (vec (Fin l) (vec (Fin N) (same (A:=Bool))))
abbrev given (S : Link K K) (r n N l : ℕ) :=
  pair (pair (thin S r n) (Shape.wt n)) (packed S r n N l)

theorem valLabel (x : Lab r n) : Scanning.Good C w b ((label r n).repr x) := by
  apply good_array.mpr
  intro i
  cases x i with
  | none => exact good_empty
  | some j => exact good_some.mpr good_nat

theorem wt (x : Wt n) : Scanning.Good C w b ((Shape.wt n).repr x) :=
  good_array.mpr (fun _ => good_real)

theorem ht (x : Layer.Height n) : Scanning.Good C w b ((height n).repr x) :=
  good_array.mpr (fun _ => good_nat)

theorem goodSetup (x : Rapid.Input K r n N l)
    (hw : C.g.short b w)
    (ha : ∀ u, Values x.2.1.A.1 u → C.g.short b (w*u))
    (hb : ∀ u, Values x.2.1.B.1 u → C.g.short b (w*u)) :
    Scanning.Good C w b ((given (shadow C) r n N l).repr (Rapid.setup x)) := by
  let z := x.2.1
  have hn := (valLabel (C:=C) (w:=w) (b:=b) z.names.1).pair (valLabel z.names.2)
  have hy := (wt (C:=C) (w:=w) (b:=b) z.X).pair (wt z.Y)
  apply Scanning.Good.pair
  · apply Scanning.Good.pair _ (wt x.2.2)
    exact ((store (z:=z.A) ha).pair (store (z:=z.B) hb)).pair
      ((hn.pair (hy.pair ((ht z.U).pair (ht z.V)))).pair (ht z.C))
  · apply Scanning.Good.pair _ (good_array.mpr (fun _ => good_array.mpr (fun _ => good_bit)))
    exact (hy.pair ((wt x.2.2).pair (wt (Layer.dualR x.1.1 x.2.2)))).pair
      (((vectors (z:=z.A) hw ha).pair (vectors (z:=z.B) hw hb)).pair hn)

theorem givenLink (C : Machine K) (r n N l : ℕ) :
    Scanning.convert C (given (shadow C) r n N l) = given C.link r n N l := by
  simp only [given,thin,dict,record,mat,slot,packed,parts,label,names,prices,height,Shape.wt,
    Scanning.convert_vec,Scanning.convert_pair,Scanning.convert_opt,Scanning.convert_base]
  rfl

end WLMI.ThreadBits.RapidChecks
end
