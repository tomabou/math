import Rank2.Prime.FlashGood
import Rank2.Internal.Tiny

/-! Fixed-size arithmetic for each entry of the displaced normalized table. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

namespace Numeric.Flash
open Frag
variable {K : Type} [Field K] [DecidableEq K] {d m w h : ℕ} {g : Gauge K}
    {z : Fin d → K} {W : Cells m K} {k i j : Fin m} {a b t : K}

abbrev Square := Frag.Form Data (Fin 2) (Fin 2)
def y : Code Data Scalar := .seq .snd .fst
def old (i j : Fin 3) : Square := fun p q => .get (.atIdx (.atIdx .fst i) j) p q
def u (i : Fin 3) := Code.add (.lit true) (.mul y (old 0 i 1 1))
def v (i : Fin 3) := Code.add (.lit true) (.mul y (old i 0 0 0))
def left (i : Fin 3) : Square := fun p q =>
  if p = 0 then if q = 0 then .divide (.lit true) (v i) else .lit false
  else if q = 0 then .mul y (old 0 i 1 0) else u i
def right (i : Fin 3) : Square := fun p q =>
  if p = 0 then if q = 0 then v i else .lit false
  else if q = 0 then .mul y (old i 0 1 0) else .divide (.lit true) (u i)
def scale (M : Square) : Square := fun p q => .mul y (M p q)
def mid (i j : Fin 3) : Square :=
  plus (old i j) (scale (times (old i 0) (old 0 j)))
def entry (i j : Fin 3) := times (times (left i) (mid i j)) (right j)

def out : Code Data Star.Box :=
  .matrix fun p q =>
    let J := entry 1 2
    let T := entry 2 2
    if p = 0 then
      if q = 0 then .add (J 0 0) (.sub (T 1 1) (T 0 0))
      else .sub (J 0 1) (T 0 1)
    else J p q

variable (Z : Cells 3 K) (t b : K)
@[simp] theorem ev_old (i j : Fin 3) : ev (old i j) (data Z t b) = Z i j := rfl
@[simp] theorem ev_left (i : Fin 3) : ev (left i) (data Z t b) = coords Z 0 t i := by
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [ev,left,old,v,u,y,data,coords,Pulse.A,Pulse.B,H,P,R,cell]
@[simp] theorem ev_right (i : Fin 3) : ev (right i) (data Z t b) = axes Z 0 t i := by
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [ev,right,old,v,u,y,data,axes,Pulse.A,Pulse.B,H,P,R,cell]
@[simp] theorem ev_scale (M : Square) : ev (scale M) (data Z t b) = t • ev M (data Z t b) := rfl
@[simp] theorem ev_mid (i j : Fin 3) :
    ev (mid i j) (data Z t b) = Pulse.moved Z 0 t i j := by
  simp only [mid,ev_plus,ev_old,ev_scale,ev_times,Pulse.moved]
@[simp] theorem ev_entry (i j : Fin 3) : ev (entry i j) (data Z t b) = raw Z 0 t i j := by
  simp only [entry,ev_times,ev_left,ev_right,ev_mid,raw]

theorem val_out : val out (data Z t b) = shift Z 0 t 1 2 := by
  rw [out,val_matrix]
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [val_add,val_sub,←ev_apply,ev_entry,shift,delta]

abbrev Focus (m : ℕ) := Both (Star.TableW m) (Both (Cut.AddrV m) (Both Scalar Scalar))

def pick (i j : Fin m) : Code (Focus m) Data :=
  let f : Fin 3 → Cut.SelectV (Focus m) m :=
    ![.seq .snd .fst,.addr i,.addr j]
  .pair (.tab fun p => .tab fun q => (.read (.read .fst (f p)) (f q))) (.seq .snd .snd)

theorem val_pick (W : Cells m K) (k i j : Fin m) (a b : K) :
    val (pick i j) (W,k,a,b) = data (trio W k i j) a b := by
  simp only [pick,val_pair,val_seq,val_tab,val_read,val_snd,val_fst]
  congr 1
  funext p q
  fin_cases p <;> fin_cases q <;> rfl

theorem pick_ok (hl : Low g h (Focus m) (W,k,a,b)) (i j : Fin m) :
    Cost g (pick i j) (W,k,a,b) (data (trio W k i j) a b) 128 (Atomic.roof 128 h) := by
  apply Atomic.cost hl _ (val_pick ..)
  simp only [pick,cap,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  exact (show 84 ≤ 128 from by decide)

end Numeric.Flash

end Rank2.Prime
