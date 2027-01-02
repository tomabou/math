import NR15.Cedar.Refill
import NR53.RapidLink
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cedar

open NR53 NR53.Front NR53.Phys NR53.Phys.Roll NR53.Phys.Reader NR53.Phys.Reader.Collect
open NR53.Branched NR53.Branched.Refill NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m k l t r s b : ℕ}
  {z : Layer F} {f g y : Replace.Packet F}
  {i j : Fin n} {x : Refill.File F} {a : Fin n → Fin n} {p : Fin n → ℤ}
  {S : Set (Fin n)} {h : Fin n → Pile F} {d : Plate F n}
  {u v : Pile F}

theorem split_path (m : AtHead z a p h S j d t) (i : Fin n) (f g : Replace.Packet F)
    (q : film g i.val = packed (kids z) i.val ++ film f i.val) :
    packed (tail z) i.val ++ film (push z g) i.val =
    packed z i.val ++ film f i.val := by
  rw [pushed m.size,q]
  by_cases g : a i = j
  · have e := (m.mask i).mpr g
    have k := m.old i (m.here g)
    have y := (m.head i (m.here g)).trans ((congrArg Fin.val g).trans m.chosen.symm)
    have p₀ := m.points.exists_at _ g
    have l : (z.2.2 i.val).1 = (z.2.2 (pivot z)).1 :=
      k.len.trans ((m.len i g).trans (by rw [m.chosen,m.length]))
    have r : 0 < (z.2.2 i.val).2.1 := p₀.trans_eq k.height.symm
    simp only [packed,tail,isolate,kids,m.size,tab_in _ _ i.isLt,e,ite_true,
      Bool.false_eq_true,ite_false,cons_path r,y,l]
    rfl
  have e := (m.mask i).not.mpr g
  simp only [packed,tail,isolate,kids,m.size,tab_in _ _ i.isLt,ite_eq_right e,
    Bool.false_eq_true,ite_false,List.nil_append]
  rfl

theorem walk_path (y : Rapid.Good n z) (i : Fin n) (b : Roll.depth z < k) (f : Replace.Packet F) :
    film (walk k z f).1 i.val = packed z i.val ++ film f i.val := by
  induction k generalizing z f with
  | zero => omega
  | succ k ih =>
    cases h : pending z with
    | false =>
      rw [Collect.done h]
      have e : (z.2.2 i.val).2.1 = 0 := by
        by_contra! e
        have g : active z i.val = true := decide_eq_true (Nat.pos_of_ne_zero e)
        exact Bool.false_ne_true (h.symm.trans (Rapid.focus_pick (i.isLt.trans_eq y.size.symm) g).1)
      rw [packed,path,e,trace,List.nil_append]
    | true =>
      rw [Collect.step h]
      obtain ⟨g,r,c,m,_,_,_,_,_,_,_,_,_,q,_⟩ := y.opened h
      refine (ih r (by omega) (push z (walk k (kids z) f).1)).trans ?_
      exact split_path q i f _ (ih g (by omega) f)

theorem extracted (y : Rapid.Good n z) (i : Fin n) :
    film (Collect.extract z) i.val = packed z i.val :=
  (walk_path y i (Nat.lt_succ_self _) (Collect.start z)).trans (List.append_nil _)


end NR15.Cedar
