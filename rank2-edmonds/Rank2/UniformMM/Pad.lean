import Rank2.UniformMM.Tower
import Rank2.Padding

/-! The same two comparisons implement zero extension and final trimming. -/
set_option autoImplicit false
namespace Rank2.UniformMM
open MM.Formula Emission
variable {h w q a b c u v s t H : ℕ} {A : Shape}

def cell (p : Emit A (Grid a b)) (x : Fin h) (y : Fin w) : Emit A .num :=
  if hx : x.val < a then
    if hy : y.val < b then (p.get ⟨x.val,hx⟩ ⟨y.val,hy⟩).charge 4
    else zero.charge 2
  else zero.charge 1

def resize (h w : ℕ) (p : Emit A (Grid a b)) : Emit A (Grid h w) :=
  (matrix (cell p)).charge p.work

def wrap (h w q : ℕ) (E : Engine) : Product h w q :=
  ((pair (resize E.h E.q fst) (resize E.q E.w snd)).seq E.prog).seq (resize h w arg)

def inclusion (hu : h ≤ a) : Fin h ↪ Fin a :=
  ⟨Fin.castLE hu, fun _ _ he => Fin.ext (congrArg (@Fin.val a) he)⟩

theorem lookup {X : Type*} (hu : h ≤ a) (f : Fin h → X) (z : X) (i : Fin a) :
    MM.slot (inclusion hu) f z i = if t : i.val < h then f ⟨i.val,t⟩ else z := by
  split
  · rename_i t
    exact MM.slot_up _ f z ⟨i.val,t⟩
  · rename_i t
    apply MM.slot_out
    rintro ⟨j,rfl⟩
    exact t j.isLt

theorem resize_pad (p : Emit A (Grid h w)) (hu : h ≤ a) (hv : w ≤ b) :
    (resize a b p).code = MM.padCode (inclusion hu) (inclusion hv) p.code := by
  simp only [resize, code_charge, code_matrix, MM.padCode]
  refine congrArg Code.matrix (funext fun i => funext fun j => ?_)
  simp only [lookup, cell]
  split
  · split <;> rfl
  · rfl

theorem resize_trim (hu : h ≤ a) (hv : w ≤ b) :
    (resize h w (arg : Emit (Grid a b) _)).code = MM.trimCode (inclusion hu) (inclusion hv) := by
  simp only [resize, code_charge, code_matrix, MM.trimCode]
  refine congrArg Code.matrix (funext fun i => funext fun j => ?_)
  rw [cell, dite_eq_left (i.isLt.trans_le hu), dite_eq_left (j.isLt.trans_le hv)]
  rfl

theorem wrap_valid {E : Engine} (hp : MM.Valid E.prog.code t H)
    (hu : h ≤ E.h) (hv : w ≤ E.w) (hs : q ≤ E.q) :
    MM.Valid (wrap h w q E).code
      (Code.matCost E.h E.q 4 + Code.matCost E.q E.w 4 + t + Code.matCost h w 4) H := by
  have p := MM.valid_pad (inclusion hu) (inclusion hv) (inclusion hs) hp
  simp only [Fintype.card_fin] at p
  rw [wrap, code_seq, code_seq, code_pair, resize_pad _ hu hs, resize_pad _ hs hv, resize_trim hu hv]
  exact p

theorem resize_work (p : Emit A (Grid a b)) (hp : p.work = 1)
    (ha : h*w ≤ t) (hh : h ≤ t) (hr : 1 ≤ t) :
    (resize h w p).work ≤ 25*t + 1 := by
  refine Nat.add_le_add (grid_bound (c := 9) ?_ ha hh hr) hp.le
  intro i j
  simp only [cell]
  split
  · split
    · change p.work + 2 + 2 + 4 ≤ 9
      omega
    · exact (by decide : 1+2 ≤ 9)
  · exact (by decide : 1+1 ≤ 9)

theorem wrap_work (E : Engine) (hu : E.h*E.q ≤ t) (hv : E.q*E.w ≤ t)
    (hw : h*w ≤ t) (ha : E.h ≤ t) (hb : E.q ≤ t) (hc : h ≤ t)
    (hr : 1 ≤ t) : (wrap h w q E).work ≤ E.prog.work + 81*t := by
  have h₁ := resize_work (fst : Emit (Input h w q) _) rfl hu ha hr
  have h₂ := resize_work (snd : Emit (Input h w q) _) rfl hv hb hr
  have h₃ := resize_work (arg : Emit (Grid E.h E.w) _) rfl hw hc hr
  simp only [wrap, seq, pair]
  omega

end Rank2.UniformMM
