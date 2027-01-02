import NR15.SweepScan.Pass

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Rake

open NR53 NR53.Front NR15.Scan Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {i j k l n m h b p q u v r t : ℕ} {a : Desk F} {x : Front.Data F}
  {z : Front.Job F} {K : Mem Bool} {σ w : Mem ℕ}

def warm (x : Front.Data F) (a : Desk F) (j : ℕ) : Bool :=
  !(decide ((lookup x a j).1.2.1 = 0)) && (lookup x a j).1.2.2

theorem open_only (g : Fit x h σ) (p : keep x σ i = false)
    (w : Jump.stop (remaining (keep x σ) a) x.1.1 i) :
    eligible x a i = (warm x a i && !decide (i = (lookup x a i).1.1)) := by
  have l := g.changed i p
  have b := w.resolve_left l.ne
  have e : i ≠ x.2.1 i := by
    intro q
    have r := g.retain l
    rw [← q] at r
    simp [p] at r
  simp [remaining,p] at b
  cases f : (lookup x a i).1.2.2 <;> simp [eligible,warm,b,e,f]

theorem dormant (g : Fit x h σ) (p : keep x σ i = false)
    (q : keep x σ j = false) (u : warm x a i = false) :
    eligible x a j = false := by
  have e : j ≠ x.2.1 j := by
    intro y
    have e := g.retain (g.changed j q)
    rw [← y] at e
    simp [q] at e
  have v : lookup x a j = lookup x a i := by simp [lookup,g.skip i p,g.skip j q]
  unfold warm at u
  cases f : (lookup x a i).1.2.2 <;> simp [eligible,v,e,f] at u ⊢
  simp [u]

theorem only_once (g : Fit x h σ) (p : keep x σ i = false) (q : keep x σ j = false)
    (u : Jump.stop (remaining (keep x σ) a) x.1.1 i)
    (v : Jump.stop (remaining (keep x σ) a) x.1.1 j)
    (b : i < j) (y : eligible x a i = false) (z : warm x a i = true) :
    eligible x a j = true := by
  have w : lookup x a j = lookup x a i := by simp [lookup,g.skip i p,g.skip j q]
  rw [open_only g p u,z] at y
  simp at y
  rw [open_only g q v,show warm x a j = warm x a i by rw [warm,warm,w],z,w,← y]
  simp [b.ne']

theorem keep_next (k : K i = true) :
    remaining K (visit (burn x r i a)) = remaining K a := by
  funext j
  unfold visit
  split
  · by_cases e : j = i
    · subst j;simp [remaining,k]
    simp only [remaining,Front.write,book,post,burn,point,store_other _ _ e]
  rfl

theorem drop_next (k : K i = false) (p : eligible x a i = true) :
    remaining K (visit (burn x r i a)) = Jump.drop (remaining K a) i := by
  funext j
  unfold visit
  simp only [burn,point,p,ite_true,Front.write,book,post]
  by_cases e : j = i
  · subst j;simp [remaining,Jump.drop,k,store_same,point]
  simp only [remaining,Jump.drop,point,store_other _ _ e]


end NR15.Rake
