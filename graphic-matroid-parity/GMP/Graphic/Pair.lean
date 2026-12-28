import GMP.Graphic.Placement

/-!
# The two short columns give the same Schur entry

The data for one side can use F4 or the private entrance formula.
One-sided replacement is available when the regions meet.
-/

namespace GMP.Graphic.Shell

open Matrix Finset

variable {A I : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    {H K : Shell A} {N : Mat I I} {lev : I → ℤ} {guard : I → Prop}
    {B : Mat A I} {D f g : ℤ} {h h' y y' : Vec A} {v u : Vec I}

namespace Placement

variable {p : H.Placement N lev guard B D} {k : K.Placement N lev guard B D}

def Small (h : Vec A) := (univ.filter (fun i => h i ≠ 0)).card ≤ 2

structure Short (p : H.Placement N lev guard B D) (f : ℤ) (h x : Vec A) : Prop where
  card : Small x
  effect : LocalChange N lev guard p.region f (D-f) ((h-x) ᵥ* B)

theorem fromExit {e : A} {q : Candidate A} (hf : H.t < f)
    (proof : Calculation e f h H q) (one : H.beta e = 1)
    (a : p.Local h) (b : p.Local (H.short e h q)) :
    p.Short f h (H.short e h q) :=
  ⟨short_support H e h q, p.calculated hf proof one a b⟩

theorem fromPrivate {e : A} (extract : h ᵥ* H.rep = Pi.single H.terminal 1)
    (reader : H.Reader e) (hf : H.t < f) (low : H.day-f < H.t)
    (a : p.Local h) (b : p.Local (Pi.single e 1)) :
    p.Short f h (Pi.single e 1) := by
  refine ⟨?_,p.difference hf a b fun _ ok => private_probe h extract reader hf low ok⟩
  have hsub : (univ.filter fun i => (Pi.single e 1 : Vec A) i ≠ 0) ⊆ {e} := by
    intro i hi
    by_contra ne
    simp only [mem_singleton] at ne
    simp [ne] at hi
  exact (card_le_card hsub).trans (by simp)

omit [DecidableEq A] in
theorem Short.single (a : p.Short f h h') (reg : N.det ≠ 0) (bound : Ceiling N lev D)
    (hv : Above lev f v) (gv : ∀ i ∈ p.region, guard i → v i = 0) :
    (u + (h-h') ᵥ* B) ⬝ᵥ N⁻¹ *ᵥ v = u ⬝ᵥ N⁻¹ *ᵥ v := by
  rw [add_dotProduct, a.effect.one_side reg (by rwa [show f + (D-f) = D by omega]) hv gv,
    add_zero]

omit [DecidableEq A] in
/-- The supports and the paired replacement identity are conclusions
of the same pair of local calculations. -/
theorem Short.pair (a : p.Short f h h') (b : k.Short g y y') (fg : f+g = D)
    (d : Disjoint p.region k.region) (reg : N.det ≠ 0) (sym : Nᵀ = N)
    (bound : Ceiling N lev D)
    (hu : Above lev g u) (gu : ∀ i ∈ k.region, guard i → u i = 0)
    (hv : Above lev f v) (gv : ∀ i ∈ p.region, guard i → v i = 0) :
    Small h' ∧ Small y' ∧
      (u + (h-h') ᵥ* B) ⬝ᵥ N⁻¹ *ᵥ (v + (y-y') ᵥ* B) = u ⬝ᵥ N⁻¹ *ᵥ v := by
  have dx := a.effect
  have dy := b.effect
  rw [show D-f = g by omega] at dx
  rw [show D-g = f by omega] at dy
  exact ⟨a.card,b.card,dx.simultaneous dy d reg sym (fg.symm ▸ bound) hu gu hv gv⟩

end Placement
end GMP.Graphic.Shell
