import FastLDMI.TS2.Gauge.Mark

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global
noncomputable section
namespace Gauge

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {D : V → Prop} {y z : Store V K} {o : V → ℤ}
    {t : Twig V K} {R J : Matrix V V K}

open Star (unitVec)
variable {b₀ : V} {f g₀ : V → K}

open Motion Port

def Probe (B : Matrix V V K) (J : Finset V) (f : V → K) :=
  ∀ (z : V → K) (b : K), Supp J z → f ⬝ᵥ z = 0 →
    (∀ j ∈ J, (B *ᵥ z) j = b * f j) → z = 0 ∧ b = 0

def extra (f : V → K) : H V → K := Sum.elim f 0

variable {S T : Finset V}

theorem supplement (p : KernelTest (extend B) (S.disjSum T) (source _ _) (extra f)) :
    T.Nonempty := by
  by_contra a
  rw [not_nonempty_iff_eq_empty] at a
  apply one_ne_zero (p 0 1 0 (fun _ _ => rfl) (dotProduct_zero _) (dotProduct_zero _) ?_).2.1
  rintro (i|i) n
  · simp [source]
  simp [a] at n

theorem lifted (p : KernelTest (extend B) (S.disjSum T) (source _ _) (extra f)) :
    Probe B S f := by
  intro z b n k w
  obtain ⟨t,_,v⟩ :=
    p (extra z) 0 b (by
      rintro (i|i) l
      · exact n _ (fun a => l (inl_mem_disjSum.mpr a))
      rfl) (by simp [extra,dotProduct,Fintype.sum_sum_type,source])
      (by simpa [dotProduct,extra,Fintype.sum_sum_type] using k)
      (by
        rintro (i|i) l <;> rw [extend_mv,zero_smul,zero_add]
        · exact w _ (inl_mem_disjSum.mp l)
        simp [extra])
  exact ⟨funext fun i => congrFun t (inl i),v⟩

theorem ofPass {m : V → V} (k : Star.Pass (head m {h}) (extend B) (source _ _) (extra f)) :
    ∃ r, Distinct m r ∧ Probe B (spread m r ∪ {h}) f := by
  obtain ⟨D,x,y⟩ := (Port.pass_iff ..).mp k
  obtain ⟨r,T,a,t,_,v⟩ := Motion.expose x
  rw [v] at y
  have u : T = {h} := Subset.antisymm t (singleton_subset_iff.mpr (by
    obtain ⟨i,p⟩ := supplement y
    rwa [←mem_singleton.mp (t p)]))
  rw [u] at y
  exact ⟨r,a,lifted y⟩

end Gauge

end
end FastLDMI.TS2
