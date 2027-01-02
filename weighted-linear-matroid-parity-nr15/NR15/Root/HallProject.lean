import NR15.Root.HallPivot

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hall
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

variable {F : Type} [Field F] {P V R H E D Q W : Finset ℕ} {A B C : Columns F}
    {a b c d x y : Col F} {i j k : ℕ} {m : ℕ → ℕ}

variable (p : Pivot R V A B a b P E m)
include p

theorem Pivot.project (o : Tilt.Owned R V A C a b D Q)
    (r : Reach R V B a b P i) (z : Project V A a b P i x) :
    Project V C a b P i x := by
  refine ⟨fun j h => ?_,z.first,z.second⟩
  by_cases c : j ∈ D
  · by_contra n
    have h₀ := sub_ne_zero.mpr (Ne.symm n)
    obtain ⟨k,t,l,_,_,u,_,y⟩ := o.pick _ c _ (insert_subset r.row.1 p.best.sub)
      (Function.update (-x) i 1) ((Tilt.read_act r.row.2 x _).trans_ne h₀)
    rw [Tilt.read_act r.row.2] at y
    apply y
    rcases l.eq_or_lt with rfl|l
    · exact sub_eq_zero.mpr (z.transit _ h).symm
    exact p.lost r z (mem_inter.mp h).1 t l u
  rw [o.same _ c,z.transit _ h]

theorem Pivot.inverse (o : Tilt.Owned R V A C a b D Q)
    (h : Pair V C a b P) (r : Reach R V B a b P i) (y : Project V C a b P i x) :
    Project V A a b P i x := by
  obtain ⟨w,z⟩ := p.best.ok.project i
  have l := y.unique h (p.project o r z)
  have eq (c : Col F) : DP.read P x c = DP.read P w c :=
    read_congr l (fun _ _ => rfl)
  exact ⟨fun _ j => (eq _).trans (z.transit _ j),(eq _).trans z.first,
    (eq _).trans z.second⟩

theorem Pivot.clear (r : Reach R V B a b P i) (z : Project V A a b P i x)
    (d : ∀ j ∈ R, i ≤ j → c j = 0) : act P i x c = 0 :=
  p.forward.stays_zero p.best.sub r
    ((p.turned.switch.project p.best.sub r.row.1).mpr z) d

theorem Pivot.dead (r : Reach R V B a b P i) (z : Project V A a b P i x)
    (s : j ∈ V) (n : ¬ Reach R V B a b P j) (q : j ∉ P) :
    act P i x (B j) = 0 :=
  by_contra fun y => n (r.next (p.sub s) q s
    ((p.turned.switch.project p.best.sub r.row.1).mpr z) y)

end NR15.Root.Hall
