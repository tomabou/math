import NR15.Root.HighRoutes

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Lines
open NR53.Phys NR53.Skew NR53.Front NR53.Wedge
variable {F U H : Type} [Field F] [DecidableEq F] {n : ℕ} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {d : Gap (Fin n)}
  {z : Cabinet F} {s : Search.Labels} {a : Mem ℕ}

structure Traced (d : Gap (Fin n)) (R : Hubs D H) (q : Fin n → ℤ)
    (a : Mem ℕ) (s : Search.Labels) : Prop where
  same : ∀ i j, R.ofAxis i = R.ofAxis j → Link d (score s) i j 0
  edge : ∀ i j, D.B i j ≠ 0 → Link d (score s) i j (q i + q j)
  seed : ∀ i : Fin n, a i.val ≤ score s i
  point : ∀ i : Fin n, 0 < score s i → ∃ j : Fin n,
     (s i.val).2 = j.val ∧ d.val j i + score s i ≤ a j.val

theorem trace (v : InputOK R z.1.1.1.1) (l : Respects d z)
    (p : Search.Optimal (graph F) (prepare (raw z a)) s) :
    Traced d R (evalAt n z.1.1.1.2) a s := by
  have hi (i : Fin n) : i.val < (raw z a).1.1.1 := i.isLt.trans_eq v.length.symm
  constructor
  · intro i j e
    have h : d.val i j = 0 :=
      l.same _ _ (by rw [(printed v).1];exact congrArg R.hub e)
    have u : score s i = score s j := by
      have q := linked p
      exact (q.home (proper v a) (hi i)).trans
        ((congrArg (fun b => (s b).1) ((v.hub i).trans
          ((congrArg (fun b => (R.hub b).val) e).trans (v.hub j).symm))).trans
          (q.home (proper v a) (hi j)).symm)
    exact ⟨h.le,by rw [u,add_zero],by rw [u,add_zero]⟩
  · intro i j e
    have y : edge z.1.1.1.1 i.val j.val ≠ 0 := by rwa [v.mat]
    have y' : edge z.1.1.1.1 j.val i.val ≠ 0 := by rwa [v.mat,D.form.entry,neg_ne_zero]
    have l₀ := l.edge i j y
    have m := d.nn i j
    have u := limit p (hi i) (hi j) y
    have t := limit p (hi j) (hi i) y'
    simp only [raw] at u t
    refine ⟨l₀,?_,?_⟩ <;> unfold score evalAt at * <;> omega
  · exact fun i => p.lower _ (hi i)
  intro i e
  obtain ⟨b,hb,t⟩ := route v l (p.path i.val (hi i) e) e
  exact ⟨b,hb,by simpa only [hb,score] using t i rfl⟩

end Lines
end NR15.Root.High
