import NR15.Root.HallRotate

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hall
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

variable {F : Type} [Field F] {P V R H E D Q W : Finset ℕ} {A B C : Columns F}
    {a b c d x y : Col F} {i j k : ℕ} {m : ℕ → ℕ}

structure Pivot (R V : Finset ℕ) (A B : Columns F) (a b : Col F)
    (P E : Finset ℕ) (m : ℕ → ℕ) : Prop where
  sub : V ⊆ R
  best : Best R (Pair V A a b) P
  turned : Tilt.Turn R V A B P E m
  forward : Forward R V B a b P

theorem light_pivot (s : V ⊆ R) (t : Triangle R V A) (r : DP.Ordered R V)
    (g : Light R V A H) (u : Tilt.Turn R V A B P E m) (w : Best R (Pair V A a b) P) :
    Pivot R V A B a b P E m :=
  ⟨s,w,u,(g.turn u (g.active t w.sub w.ok)).2.forward (turns u t) r (turn_top s u w)⟩

variable (p : Pivot R V A B a b P E m)
include p

theorem Pivot.copy (r : Reach R V B a b P i) (z : Project V A a b P i x)
    (u : k ∈ E) : act P i x (A k) = 0 := by
  obtain ⟨j,v,_,_,e,_⟩ := p.turned.change _ u
  have d : read P x (A j) = read P x (A k) :=
    read_congr (fun _ _ => rfl) (fun _ m => e _ (p.best.sub m))
  rw [act,← d,z.transit _ v,e i r.row.1,sub_self]

theorem Pivot.lost (r : Reach R V B a b P i) (z : Project V A a b P i x)
    (s : j ∈ P) (t : k ∈ V) (h : j < k) (u : Tilt.Twin V A a b j k) :
    act P i x (A k) = 0 := by
  by_cases c : k ∈ E
  · exact p.copy r z c
  by_contra n
  have g := p.turned.switch
  have y := r.next (p.sub t) (fun q => h.ne (u.unique p.best.ok s q)) t
    ((g.project p.best.sub r.row.1).mpr z) (by rw [p.turned.same _ c]; exact n)
  have w := (g.project p.best.sub (p.sub t)).mpr (u.project s)
  have e := p.forward _ y _ w j s h.le
  simpa using e

theorem Pivot.quiet (r : Reach R V B a b P i) (z : Project V A a b P i x)
    (s : j ∈ P) : Tilt.Quiet V A a b j (insert i P) (Function.update (-x) i 1) := by
  intro k t h u
  rw [Tilt.read_act r.row.2,p.lost r z s t h u]

end NR15.Root.Hall
