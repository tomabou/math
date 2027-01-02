import NR15.Scan.Only

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Scan

open NR53 NR53.Front
variable {F : Type} [Field F] [DecidableEq F] {ι X Y : Type*}
  {T : ι → ℝ} {i j k l n m h b p q : ℕ} {a : Desk F} {x : Front.Data F}
  {z : Front.Job F} {u v : Mem ℕ} {r : Mem Bool} {s : Ids}
variable {σ : Mem ℕ} {b₀ : Info} {a₀ : ℕ × ℕ × F}

theorem Fit.color (g : Fit z.1.1 h σ) (v : nonzero z) (i : ℕ) :
    recolor z (partialInfo h σ z) i = recolor z (info z) i := by
  have p := g.partial
  have q (j) : combine z (partialInfo h σ z) j = combine z (info z) j := by
    simp only [combine,choose,Front.member,existsHit,p.1,p.2]; rfl
  rw [recolor,q,recolor]
  by_cases w : z.1.1.2.1 i = z.1.1.2.1 (point z)
  · have b : combine z (info z) i = combine z (info z) (point z) := by
      simp only [combine,Front.member,key,atOld,Front.lookup,w]; rfl
    simp only [b,light,show (combine z (info z) (point z)).1.2.1 ≠ 0 from v,ite_false]
  simp only [light,g.hits i w]

theorem Fit.identical (g : Fit z.1.1 h σ) (v : nonzero z) :
    Front.write z (partialInfo h σ z) = Front.write z (info z) := by
  have r : recolor z (partialInfo h σ z) = recolor z (info z) := funext (g.color v)
  have p := g.partial
  have t : moveLink z (partialInfo h σ z) = moveLink z (info z) := by
    funext i; simp only [moveLink,Front.member,existsHit,p.1,p.2]; rfl
  simp only [Front.write,r,pointers,t,existsHit,p.1] <;> rfl

theorem Fit.retain (g : Fit x h σ) (q : j < x.1.1) :
    keep x σ (x.2.1 j) = true :=
  decide_eq_true ((g.alone j q _).mpr rfl)


end NR15.Scan
