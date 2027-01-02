import NR15.Flag.GlassChain
import NR15.Root.MdSlice
import NR53.FrameRunApply

/-! The first entry of a run is found by bisection. The recorded
index of the unique nonzero coefficient is inherited unchanged. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Glass
open NR53 NR15.Run Finset
variable {F : Type} [Field F] [DecidableEq F]
    {a b c i j k t m n w d : ℕ}
    {q : Mem ℤ} {x : Mem ℕ} {y : Mem F}
    {ι : Type*} {T U : ι → ℝ}

variable {κ : Replace.Packet F} {u : Ids}

open NR53.Branched NR53.Branched.Refill
open NR53.Postorder.Split NR53.Contacts.Remap NR53.Repair.Actual NR53.Repair.Actual.Forest
open NR15.Root
variable {D : NR53.Postorder.Split.Table} {p₀ : Mem ℕ} {χ : Fin n → Bool}
    {x₀ : Refill.File F}


def reach (κ : Replace.Packet F) (D : Postorder.Split.Table) (k i t : ℕ) :=
  if decide (t < Postorder.Split.cut D k) then false else
  if decide (t < Postorder.Split.cut D (k+1)) then has κ i t else true

def entrance (κ : Replace.Packet F) (D : Postorder.Split.Table) (k i : ℕ) :=
  Bisect.boundary (reach κ D k i) κ.1

def ranges (n : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table) (p : Mem ℕ) :
    Fast.Ranges :=
  (D,tab (fun _ => 0) D.1 (fun k => tab 0 n (entrance κ D k)),
     tab (fun _ => 0) D.1 (fun k => tab 0 n (fun i => p (k*n+i))))

namespace Charts
variable [NeZero n] (h : Slice.Raw n χ κ D p₀)
include h
local notation "pt" => Postorder.Split.cut

theorem laminar : Ordered n κ := by
  intro i p j e a b v u r s t
  exact h.nested (i:=⟨i,p⟩) v u r s (show (⟨j,e⟩ : Fin n) ∈ Old.area n κ a from t)

theorem limit (e : k < D.1) (i : ℕ) :
    pt D k ≤ entrance κ D k i ∧ entrance κ D k i ≤ pt D (k+1) ∧
      (entrance κ D k i < pt D (k+1) → has κ i (entrance κ D k i)) ∧
      (pt D k < entrance κ D k i → has κ i (entrance κ D k i-1) = false) := by
  have y := h.blocks.step _ e
  have b : pt D (k+1) ≤ κ.1 := h.blocks.upper e
  let u := entrance κ D k i
  have g : reach κ D k i κ.1 = true := by simp [reach,not_lt.mpr b,not_lt.mpr (y.le.trans b)]
  obtain ⟨z,v,w⟩ : u ≤ κ.1 ∧ reach κ D k i u = true ∧
      (0 < u → reach κ D k i (u-1) = false) := Bisect.spec g
  have l : pt D k ≤ u := by by_contra! q; simp [reach,q] at v
  have r : u ≤ pt D (k+1) := by
    by_contra! q
    specialize w (by omega)
    simp [reach,show ¬u-1 < pt D k by omega, show ¬u-1 < pt D (k+1) by omega] at w
  refine ⟨l,r,?_,?_⟩
  · intro a
    change u < pt D (k+1) at a
    simpa [reach,not_lt.mpr l,a] using v
  intro a
  change pt D k < u at a
  specialize w (by omega)
  simpa [reach,show ¬u-1 < pt D k by omega,show u-1 < pt D (k+1) by omega] using w

theorem inside (e : k < D.1) (q : pt D k ≤ t) (b : t < pt D (k+1)) (g : i < n) :
    has κ i t ↔ entrance κ D k i ≤ t := by
  obtain ⟨l,r,s,u⟩ := limit h e i
  constructor
  · intro m
    by_contra! c
    have a := h.inclusion e q (show t ≤ entrance κ D k i-1 by omega)
      (show entrance κ D k i-1 < pt D (k+1) by omega)
      (show (⟨i,g⟩ : Fin n) ∈ Old.area n κ t from m)
    exact Bool.false_ne_true ((u (by omega)).symm.trans a)
  intro y
  exact h.inclusion e l y b (show (⟨i,g⟩ : Fin n) ∈ Old.area n κ (entrance κ D k i)
    from s (y.trans_lt b))

theorem pivot (a : t < κ.1) : κ.2.2 t (κ.2.1.2 t).1 = 1 := by
  have e := (h.proper a).diag
  let v := Old.pin n κ t
  change (rectangle κ.1 n κ.2.2 t v.val) - NR53.Skew.axis F v v = 0 at e
  rw [rectangle_in _ a v.isLt] at e
  rw [(h.proper a).addr]
  exact (sub_eq_zero.mp e).trans (by simp [NR53.Skew.axis])

theorem ready (z : x₀.tape = κ) (v : x₀.width = n) :
    Fast.Good x₀ (ranges n κ D p₀) := by
  subst κ
  refine ⟨h.blocks,?_,?_,?_⟩
  · intro k b i p
    change k < D.1 at b
    have q := limit h b i
    simp only [ranges,tab_in _ _ b,tab_in _ _ (show i < n from p.trans_eq v)]
    exact ⟨q.1,q.2.1⟩
  · intro k b o t u i e
    change k < D.1 at b
    simp only [ranges,tab_in _ _ b,tab_in _ _ (show i < n from e.trans_eq v)]
    exact inside h b t u (e.trans_eq v)
  intro k b o t u i e f
  change k < D.1 at b
  simp only [ranges,tab_in _ _ b,tab_in _ _ (show i < n from e.trans_eq v)]
  have a : o < x₀.tape.1 := u.trans_le (h.blocks.upper b)
  change x₀.tape.2.2 o i - (if decide (i = (x₀.tape.2.1.2 o).1) then 1 else 0) ≠ 0 at f
  have s : i ≠ (x₀.tape.2.1.2 o).1 := by
    intro w
    rw [w,pivot h a,ite_eq_left (decide_eq_true rfl),sub_self] at f
    exact f rfl
  have y : x₀.tape.2.1.1 = n := h.sound.width
  rw [ite_eq_right (show decide (i = _) ≠ true from fun p => s (of_decide_eq_true p)),
    sub_zero] at f
  have r : p₀ (k*x₀.tape.2.1.1+i) = o :=
    h.sound.tracks k b o t u i ((e.trans_eq v).trans_eq y.symm) s f
  rwa [y] at r

end Charts
end NR15.Flag.Glass
