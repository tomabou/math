import FastLDMI.Arms.TJ.Shield.Pins

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Shield

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j : V}
    {k n q c : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}
    {G : TF.Book V K n} {e : Fin n} {Q : V → ℤ} {a : K}
    {u : ℕ → Bool}

variable {Y : Pins V}

theorem locked_grade (Y : Pins V) (x : ∀ p, Mono s Q (F.arm p)) :
    ∀ p, Mono s Q ((locked Y F).arm p) := by
  intro p
  dsimp only [locked]
  cases Y.owner p.val with
  | none => exact drop_mono _ (x _)
  | some i =>
    intro a _ n b _ t
    have u : a = i := Classical.byContradiction fun d => n (by simp [d])
    have v : b = i := Classical.byContradiction fun d => t (by simp [d])
    rw [u,v]

theorem Assigned.hidden (y : Assigned D m A F Y)
    (v : F.Rule h B A) (q : Sparse h B A.zone D m)
    (b : Hidden (erased D m A.zone) F u) :
    Hidden (erased D m A.zone) (locked Y F) u := by
  refine ⟨?_,fun i => ((y.equivalent v q).audit (audit_of_hidden b) i).mp,b.count⟩
  intro i z
  dsimp only [locked]
  cases e : Y.owner i.val with
  | none => exact drop_supp _ (b.vanish _ z)
  | some j =>
    obtain ⟨a,t⟩ := (y.slot i j).mp e
    exact (t.2 (vanish (unit_blank (exposed_away ((y.marked _).mp a))) (b.vanish _ z))).elim

theorem Assigned.dot (y : Assigned D m A F Y) (p : Fin n) (r : V → K) :
    r ⬝ᵥ (project (erased D m A.zone) (locked Y F)).arm p =
      match Y.owner p.val with
      | none => drop Y.mask r ⬝ᵥ (project (erased D m A.zone) F).arm p
      | some i => r i := by
  rw [project_dot]
  dsimp only [locked]
  cases g : Y.owner p.val with
  | none =>
    rw [dot_drop,project_dot]
    congr 1
    ext i
    by_cases b : i ∈ Y.mask <;> simp [drop,b]
  | some i =>
    rw [Star.dot_unit]
    exact if_neg (exposed_away ((y.marked i).mp ((y.slot _ _).mp g).1))

theorem locked_extended {o : Extended.Reply V K}
    (p : Input h B A D m) (v : F.Rule h B A)
    (q : Hidden (erased D m A.zone) F o.omitColumn)
    (g : ∀ z, Colors B A.zone z → Mono A.zone z A.normal → ∀ i, Mono A.zone z (F.arm i))
    (y : Assigned D m A F Y) (e : o.label = Y.label)
    (a : o.pivot ∈ A.zone ∧ A.normal o.pivot ≠ 0)
    (b : ∀ i ∈ A.zone, i ∈ D → A.normal i ≠ 0 → o.pivot = i) :
    Extended.Rule h B A D m (locked Y F) o :=
  ⟨(y.equivalent v p.sparse).rule v,fun _ w r => locked_grade _ (g _ w r),
    y.hidden v p.sparse q,fun _ z => by rw [e];exact y.isolated v z,a,b⟩

end Shield

end
end FastLDMI.Arms.TJ
