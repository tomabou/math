import Restriction

/-! # From vanishing interactions to the one-coordinate hypotheses -/
open Filter RankTwo.Interaction
set_option autoImplicit false
noncomputable section
namespace SymbolicRank

variable {I F : Type*} [Field F]

theorem Line.brack {c : F} {g h : F → V F} (lg : Line c g) (lh : Line c h) :
    Line c (fun t => bracket (g t) (h t)) := by
  let u := (Line.map (LinearMap.fst F F F) lg).mul (Line.map (LinearMap.snd F F F) lh)
  let v := (Line.map (LinearMap.snd F F F) lg).mul (Line.map (LinearMap.fst F F F) lh)
  simp only [bracket,sub_eq_add_neg]
  have w := Line.scale (RAt.scalar (-1 : F)) v
  simp only [neg_smul,one_smul] at w
  exact u.add w

namespace Net
variable [DecidableEq I] {p : Net I F} {S : I → Prop} {i j k : I} {t : F}

theorem Frame.axis_R (fr : p.Frame S) (hk : S k) (ok : p.OK (axisX k t))
    (u : Space I F) :
    p.R (axisX k t) u = ins k (t • u k) := by
  apply R_unique ok
  rw [X_axis,Pi.add_apply,← block_apply,(fr k hk).2.2,LinearMap.zero_apply,add_zero]

theorem Frame.axis_b (fr : p.Frame S) (hi : S i) (hk : S k) (ok : p.OK (axisX k t)) :
    (p.move (axisX k t)).b i = e F + t • p.block i k (e F) := by
  change p.b i + p.C (p.R (axisX k t) p.b) i = _
  rw [fr.axis_R hk ok,(fr i hi).1,(fr k hk).1,← block_apply,map_smul]

theorem Frame.axis_block (fr : p.Frame S) (hk : S k) (ok : p.OK (axisX k t))
    (u : V F) : (p.move (axisX k t)).block i j u =
    p.block i j u + t • p.block i k (p.block k j u) := by
  change p.C (p.K (axisX k t) (ins j u)) i = _
  rw [K_eq ok,LinearMap.add_apply,Module.End.one_apply,Module.End.mul_apply,
    fr.axis_R hk ok,map_add,Pi.add_apply,← block_apply,← block_apply,← block_apply,
    map_smul]

theorem Frame.axis_row (fr : p.Frame S) (hi : S i) (hk : S k)
    (ok : p.OK (axisX k t)) (u : V F) :
    (p.move (axisX k t)).row i u = u.2 + t * (p.block k i u).2 := by
  rw [Net.move_row ok,fr.axis_R hk ok,← row_apply,← block_apply,(fr i hi).2.1,
    (fr k hk).2.1,smulSecond,smul_eq_mul]

theorem Frame.row_nz (fr : p.Frame S) (hi : S i) : p.row i ≠ 0 := by
  intro z
  have h := (fr i hi).2.1 (f F)
  rw [z,LinearMap.zero_apply] at h
  exact zero_ne_one h

theorem Frame.b_nz (fr : p.Frame S) (hi : S i) : p.b i ≠ 0 := by
  rw [(fr i hi).1]
  exact fun h => one_ne_zero (congrArg Prod.fst h)

theorem Frame.empty_axis (fr : p.Frame S) (hi : S i) (hj : S j) (hk : S k)
    (ij : p.H i j = 0) (ik : p.H i k = 0) (jk : p.H j k = 0)
    (kj : p.H k j = 0) (ki : p.H k i = 0) :
    ¬ p.E (support [k]) i j := by
  rintro ⟨x,on,ok,nz⟩
  have hx : x = axisX k (x k) := by
    funext l
    by_cases h : l = k
    · subst l
      simp
    · simp [h,on l (by simp [support,h])]
  generalize ht : x k = t at hx
  subst x
  apply nz
  rw [fr.H_eq hi hj] at ij
  rw [fr.H_eq hi hk] at ik
  rw [fr.H_eq hj hk] at jk
  rw [fr.H_eq hk hj] at kj
  rw [fr.H_eq hk hi] at ki
  rw [H,fr.axis_row hi hk ok,fr.axis_block hk ok,fr.axis_b hj hk ok]
  rw [projSnd _ _ ki,Prod.snd_add,smulSecond,projSnd _ _ ij,
    projSnd _ _ ik,projSnd _ _ kj,Prod.snd_add,smulSecond,jk]
  simp [e]

variable [Fintype I] [Infinite F]

theorem Frame.axis_test (fr : p.Frame S) (zero : ¬ p.N S) (hi : S i) (hj : S j)
    (hk : S k) (absent : ¬ p.E (support [k]) i j) (c : F) :
    bracket (e F + c • p.block i k (e F))
      (p.block i j (e F + c • p.block j k (e F)) +
        c • p.block i k (p.block k j (e F + c • p.block j k (e F)))) = 0 := by
  let w := axisX k (1 : F)
  have ok : p.OK (0 + (0 : F) • w) := by simp
  have rownz : (p.move (0 + (0 : F) • w)).row i ≠ 0 := by
    simpa using fr.row_nz hi
  have lc (u : V F) : Line c (fun t => e F + t • u) :=
    (Line.const _).add (Line.scale RAt.param (Line.const _))
  have lj := lc (p.block j k (e F))
  have lin := (lc (p.block i k (e F))).brack
    ((Line.map (p.block i j) lj).add
      (Line.scale RAt.param (Line.map (p.block i k) (Line.map (p.block k j) lj))))
  apply lineZero lin
  filter_upwards [(OK_line ok).1,(row_line ok i).nz rownz] with t ht hn
  rw [show 0 + t • w = axisX k t by rw [zero_add]; exact (axisX_smul _ _).symm] at ht hn
  have z : (p.move (axisX k t)).H i j = 0 := by
    by_contra h
    exact absent ⟨_,On.axis (by simp [support]) _,ht,h⟩
  have b := dependent _ _ _ hn (orthogonal zero (On.axis hk t) ht hi) z
  rw [fr.axis_b hi hk ht,fr.axis_block hk ht,fr.axis_b hj hk ht] at b
  exact b

end Net
end SymbolicRank

