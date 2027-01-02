import NR15.Scan.Shape

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Scan

open NR53 NR53.Front
variable {F : Type} [Field F] [DecidableEq F] {ι X Y : Type*}
  {T : ι → ℝ} {i j k l n m h b p q : ℕ} {a : Desk F} {x : Front.Data F}
  {z : Front.Job F} {u v : Mem ℕ} {r : Mem Bool} {s : Ids}
variable {σ : Mem ℕ} {b₀ : Info} {a₀ : ℕ × ℕ × F}

theorem Fit.setup (g : Fit x h σ) : flat x σ (Front.setup x) := by
  constructor
  · intro i
    by_cases e : repr x σ i = i
    · rw [e]
    let v := fun _ : ℕ => true
    have z (l : ℕ) (l₀ : ¬ ∃ j < x.1.2, x.2.1 j = l) : bucket x.2.1 v x.1.2 l = 0 := by
      by_contra q
      obtain ⟨j,a,_,b⟩ := bucket_iff.mp q
      exact l₀ ⟨j,a,b⟩
    refine (z _ ?_).trans (z _ ?_).symm
    · rintro ⟨j,b,f⟩
      exact e (f.symm.trans ((g.alone j (b.trans_le g.width) i).mp f.symm).symm)
    rintro ⟨j,b,f⟩
    exact e (((g.alone j (b.trans_le g.width) i).mpr f.symm).trans f)
  · intro i
    simp only [Front.setup,tab,g.less,g.group]

theorem Fit.member (g : Fit z.1.1 h σ) (b : Info) (i : ℕ) :
    Front.member z b (repr z.1.1 σ i) = Front.member z b i := by
  simp only [Front.member,key,atOld,g.lookup];rfl

theorem Fit.write (g : Fit z.1.1 h σ) (t : flat z.1.1 σ z.1.2) (b : Info)
    (m : point z < z.1.1.1.1) : flat z.1.1 σ (Front.write z b) := by
  constructor
  · intro i
    simp only [Front.write,pointers]
    split
    · simp only [paint_apply,g.within,moveLink,g.member,t.1]
    split
    · simp only [store,g.alone _ m,t.1]
    exact t.1 i
  intro i
  simp only [Front.write,paint_apply,g.within,recolor,combine,g.member,g.group,
    atOld,g.lookup,t.2]


end NR15.Scan
