import NR15.Last.Live

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Last

open NR53 NR53.Skew NR15.Root.Index NR15.Root.DNS Finset
variable {F : Type} [Field F] [DecidableEq F]
  {n m k u w t l d R G : ℕ} {X Y A : Grid F} {s z : Stack} {y : Answer}
  {P Q S T : Finset ℕ} {J : Type} [Fintype J] {j : J → ℕ} {c : J → F}

open NR53.Elim

def loc (n w t : ℕ) (X : Grid F) := (eliminate n w t X).1
def takeRows (n w t : ℕ) (X : Grid F) := awake n w (loc n w t X)

/-- The actual row positions and pivot labels, taken in increasing row
order, give a regular minor at every prefix. No second elimination. -/
theorem all_prefix (hw : w ≤ t) (hk : k ≤ (takeRows n w t X).1) :
    Regular (pivot X k (takeRows n w t X).2 ((loc n w t X) ∘ (takeRows n w t X).2)) := by
  let p := loc n w t X
  let a := awake n w p
  let j : Fin k → ℕ := fun i => p (a.2 i.val)
  have hb (i : Fin k) : a.2 i.val < n ∧ j i < w := picked (i.isLt.trans_le hk)
  obtain ⟨l,hl,rows,all⟩ := cut_exists hk
  intro c h
  have u : Elim.Relation n X j c := by
    apply cover_relation hw (fun i => (hb i).2) (fun i => ⟨_,rows _ i.isLt,rfl⟩) _ hl
    intro i hi ha
    obtain ⟨r,e,rfl⟩ := all i hi ha
    exact congrFun h (⟨r,e⟩ : Fin k)
  obtain ⟨same,red⟩ := eliminate_spec hw n X
  funext i
  have e := (same j (fun r => (hb r).2.trans_le hw) c).mp u _ (hb i).1
  rw [sum_eq_single_of_mem i (mem_univ _)] at e
  · have f := red.pivot _ (hb i).1 (hb i).2 _ (hb i).1
    rw [ite_eq_left rfl] at f
    change (eliminate n w t X).2 _ (j i) = 1 at f
    rwa [f,one_mul] at e
  · intro r _ ne
    have g : a.2 i.val ≠ a.2 r.val := by
      intro z
      exact ne (Fin.ext ((enumerate_spec (fun i => decide (p i < w)) n).inject _
        (r.isLt.trans_le hk) _ (i.isLt.trans_le hk) z.symm))
    have f := red.pivot _ (hb r).1 (hb r).2 _ (hb i).1
    rw [ite_eq_right g] at f
    change (eliminate n w t X).2 _ (j r) = 0 at f
    rw [f,zero_mul]

theorem enough (hw : w ≤ t) (hj : ∀ a, j a < w)
    (g : ∀ i < (takeRows n w t X).1, ∑ a, X ((takeRows n w t X).2 i) (j a) * c a = 0) :
    Elim.Relation n X j c := by
  apply all_relation hw hj
  intro i hi ha
  obtain ⟨r,e,p⟩ := located hi ha
  rw [← p]
  exact g _ e


end NR15.Last
