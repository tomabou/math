import NR15.Root.HallActive

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hall
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

variable {F : Type} [Field F] {P V R H E D Q W : Finset ℕ} {A B C : Columns F}
    {a b c d x y : Col F} {i j k : ℕ} {m : ℕ → ℕ}

variable (g : Light R V A H)
include g

theorem Light.reach (s : P ⊆ H) :
    Reach R V A a b P i ↔ Reach H (V ∩ H) A a b P i := by
  constructor
  · intro r
    induction r with
    | source m n t => exact .source (g.base (mem_sdiff.mpr ⟨m,t⟩)) n (fun p => t (mem_inter.mp p).1)
    | @next i j x _ m n t u h ih =>
      have z : j ∈ H := by
        by_contra b
        have v := g.quiet _ t b
        exact h (by rw [act,v _ ih.row.1,Vanish.right (P:=P) (fun k l => v _ (s l)),sub_self])
      exact .next ih z n (mem_inter.mpr ⟨t,z⟩) ((select_project s).mpr u) h
  intro r
  induction r with
  | source m n t => exact .source (g.sub m) n (fun p => t (mem_inter.mpr ⟨p,m⟩))
  | next _ m n t u h ih =>
    exact .next ih (g.sub m) n (mem_inter.mp t).1
      ((select_project s).mp u) h

theorem Light.forward (t : Triangle R V A) (r : DP.Ordered R V)
    (w : Best R (Pair V A a b) P) : Forward R V A a b P := by
  have u := (g.best t).mp w
  have e := g.opened t r
  exact fun i y x z => u.forward e.dag e.live e.first i
    ((g.reach u.sub).mp y) x ((select_project u.sub).mpr z)

end NR15.Root.Hall
