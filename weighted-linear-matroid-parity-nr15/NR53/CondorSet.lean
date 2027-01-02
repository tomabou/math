import NR53.GrebeEmpty
import NR53.SwapReal

/-! A saved page only needs its own active children and two forms. There is no need to reconstruct the resolution at formation. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Recover
open Matrix Finset Module Skew
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  {P : FamilyOut F I} {p s : I → ℤ} {j : I} {L : Set I}
  {d : F} {z v : I → F} {w b : ℤ} {x : Ext F (I → F)}
variable {D : Type} [DecidableEq D] {A : Tagged F I D}
    {Q : H → Tagged F I D} {S : Set H} {J : Finset D} {y : Ext F (I → F)}
open Cofactor
variable {V : Type} [DecidableEq V] {a : V → H} {labels : V → Finset D}
    {g : V → F} {m : V × Bool → I → F} {l : List V}
variable [Fintype V]
  {G : Family F I U} {R : Hubs G H} [Fintype U]
  {E : R.Resolution} {k : H} {f : I → F} {B : Form F (I → F)}
variable {d₀ : I → F}

def onSet (R : Hubs G H) (S : Set H) (d₀ : I → F) (j : I) (f : I → F)
    (B : Form F (I → F)) (Q : H → Tagged F I D) :=
  move (Use Q S) ((push (rebase j f)).toLinearMap.comp B.C) (branch R j d₀)

theorem unit_onSet (r : ∀ i ∈ S, UnitAtEmpty (Q i)) :
    UnitAtEmpty (onSet R S d₀ j f B Q) := by
  rintro _ _ _ _ ⟨a,b,t,_,rfl⟩
  rw [t.unit_empty rfl r,branch_one]

theorem installed_onSet (p : I → ℤ) (a : matrixForm G.form = exactForm p B)
    (h : d₀ = Spin.atPrice p j f) :
    onSet R S d₀ j f B Q = fun J => Spin.installed (Use Q S J) p B j f := by
  unfold onSet move branch Spin.installed Spin.peak
  rw [h,a]

/-! Normalized responses for a single set of child parts, with no external resolution. -/
theorem Chosen.at_set (r : Chosen Q a labels g m) (u : Function.Injective a)
    (h : ∀ i, a i ∈ S) (e : z j = 0)
    (t : Test (merged (matrixForm G.form) g m) (project m d₀) (project m z) 0) :
    let y := up (matrixForm G.form) g m d₀ z
    Shot (onSet R S d₀ j f B Q (univ.biUnion labels)) j z (y none) (clear j (y ∘ some)) := by
  let l := (univ (α:=V)).toList
  obtain ⟨w,b,x,c,n,p⟩ := r.all (S:=S) u h
  obtain ⟨v,y,q⟩ := Cofactor.physical (matrixForm G.form) g m (l:=l) univ.nodup_toList
    (by simp [l]) d₀ z t
  dsimp only
  refine ⟨?_,clear_self _,?_⟩
  · refine ⟨w,b,_,_,mul_ne_zero n v,_,_,p,rfl,?_⟩
    conv_lhs => rw [map_smul,Recover.read,y,scaled,smul_smul]
    rfl
  · rw [clear_dot e]
    rw [dotProduct,Fintype.sum_option] at q
    simpa [Skew.cons,dotProduct,Function.comp_def] using q

end NR53.Wedge.Recover
