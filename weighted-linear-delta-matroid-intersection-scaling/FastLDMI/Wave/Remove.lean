import FastLDMI.Wave.Insert

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Wave
open Arms Dag TJ TJ.Cull
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {A L J U R Z : Finset I} {φ ψ ξ : I → I} {C : Board I K}
    {ρ η τ : I → K} {i j k p : I}
    {P Q : Script I K} {S : List (Script I K)} {T : List (I × I)}
    {o : Order I} {n : ℕ}

variable {b : Bool} {x : Column I K} {c : K}


variable (w : Dock C A p k)
include w

theorem old (g : Paint (view (symbols (put C k x)) (next k ρ c)) (step k A b) J ψ)
    (i) (e : i ∈ A) : ψ i ∈ roots A ψ := by
  obtain ⟨m,y⟩ := mem_roots.mp (g.fixed i (sub_step e))
  refine mem_roots.mpr ⟨(mem_step.mp m).resolve_right ?_,y⟩
  exact fun t => ((g.earlier i (sub_step e)).trans_lt (w.earlier e)).ne t.1

theorem deflate (z : ρ k = 0)
    (g : Paint (view (symbols (put C k x)) (next k ρ c)) (step k A b) J ψ)
    (f : Fade (view (symbols (put C k x)) (next k ρ c)) univ J) :
    On C A k ρ (J.erase k) ψ := by
  have n (i) (u : i ∈ A) : i ∈ J.erase k :=
    mem_erase.mpr ⟨w.ne u,g.sub (sub_step u)⟩
  refine ⟨⟨⟨w.base.upper,fun _ u => n _ u,w.base.active,
    fun _ _ u => w.base.special _ (mem_univ _) u⟩,old w g,fun _ u =>
      g.earlier _ (sub_step u),?_⟩,notMem_erase _ _,subset_univ _,?_⟩
  · intro i e
    have a := g.entry _ (sub_step e)
    rw [put_eq (w.ne e),put_eq (w.ne (mem_roots.mp (old w g i e)).1)] at a
    apply a.sub
    intro j v
    obtain ⟨r,q⟩ := mem_sdiff.mp v
    obtain ⟨d,r⟩ := mem_erase.mp r
    refine mem_sdiff.mpr ⟨r,fun u => q ?_⟩
    obtain ⟨e',n⟩ := mem_color.mp u
    exact mem_color.mpr ⟨(mem_step.mp e').resolve_right (fun a => d a.1),n⟩
  intro i m g'
  by_cases e : i = k
  · exact e.symm ▸ w.zero z
  have a := f.gone _ m (fun u => g' (mem_erase.mpr ⟨e,u⟩))
  rwa [put_eq e] at a

theorem start (z : ρ k = 0) : On C A k ρ (univ.erase k) id := by
  have v : Base (view (symbols C) ρ) A univ :=
    ⟨w.base.upper,w.base.sub,w.base.active,w.base.special⟩
  refine ⟨(v.trim (subset_univ _) (fun _ e => mem_erase.mpr
    ⟨w.ne e,mem_univ _⟩)).initial,notMem_erase _ _,subset_univ _,?_⟩
  intro i m d
  have y : i = k := by_contra (fun z => d (mem_erase.mpr ⟨z,m⟩))
  exact y.symm ▸ w.zero z

omit w

theorem On.zero (a : On C A k ρ L φ) : ρ k = 0 :=
  congrArg Col.e (a.fade.gone _ (mem_univ _) a.absent)


end
end FastLDMI.Wave
