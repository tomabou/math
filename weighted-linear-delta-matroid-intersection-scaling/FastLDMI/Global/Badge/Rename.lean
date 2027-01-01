import FastLDMI.Global.Badge.Problem

/-! # Compatibility with local slot numbering -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Badge
open Polar Bundle Arms Arbor Finder
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}
    {X Y : Info V K} {heads : Heads (NamesAt x e)}
    {o : W ≃ U} {s : Slots U}


def pull (o : W ≃ U) (u : Record U K) : Record W K where
  indices := univ.filter fun j => o j ∈ u.indices
  height := u.height ∘ o
  vector := u.vector.submatrix o o
  pick i := univ.filter fun j => o j ∈ u.pick (o i)

theorem pull_same (o : W ≃ U) (u : Record U K) :
    Relabel.Same o (pull o u) u :=
  ⟨fun i => mem_filter.trans (and_iff_right (mem_univ _)),fun i => rfl,fun i j => rfl,
    fun i j => mem_filter.trans (and_iff_right (mem_univ _))⟩

theorem pull_contact (X : Info V K) (x : Bed V K) (e : U → V) (o : W ≃ U) :
    X.contact x (e ∘ o) = (X.contact x e).submatrix o o := by
  have t : cutB (e ∘ o) x = (cutB e x).submatrix o o := by ext; rfl
  rw [Info.contact,Info.contact,t,gram_eq,gram_eq,← submatrix_submatrix,transpose_submatrix,
    ← submatrix_mul_equiv _ _ _ o,← submatrix_mul_equiv _ _ _ o]

theorem pull_probe (X : Info V K) (x : Bed V K) (e : U → V) (o : W ≃ U) (φ : V → K) (r : W) :
    X.probe x (e ∘ o) r φ = X.probe x e (o r) φ ∘ o :=
  funext (Relabel.mv o (X.grade.submatrix e e) (cutF e x (o r) φ))

theorem pull_extend (o : W ≃ U) (r : W) (A : Matrix U U K) (u : Record U K) :
    extendRows r (A.submatrix o o) (pull o u) =
      (extendRows (o r) A u).submatrix o o := by
  ext i j
  rw [submatrix_apply,extendRows_row,extendRows_row]
  by_cases m : i = r
  · simp [m,Star.delta]
  rw [if_neg m,if_neg (o.injective.ne m),liftArm,liftArm]
  by_cases n : j = r
  · simp [n]
  rw [eraseHub,eraseHub,Function.update_of_ne n,Function.update_of_ne (o.injective.ne n)]
  exact o.sum_comp fun t => u.vector (o i) t * A t (o j)

structure Frame (X : Info V K) (x : Bed V K) (e : U → V) (s : Slots U) : Prop where
  hub : ∀ i, e (s.hub i) = x.m (e i)
  usable : s.usable = univ
  height : s.height = X.height ∘ e

theorem Ready.frame (d : Ready P C x L X) (a : Surface P C x L)
    (t : Span C e) (z : ∀ i, e (heads i).val = i.val) :
    Frame X x e (d.family a t z).slots :=
  ⟨d.hub a t z,d.full a t z,funext (d.height a t z)⟩

theorem Frame.pullback (p : Frame X x e s) (t : Span C e)
    (m : ∀ i, e (o i) = g i) {s' : Slots W} (y : Frame X x g s') : Relabel.Frame o s' s :=
  ⟨fun i => t.inj (by rw [m,y.hub,p.hub,m]),
    fun i => by simp [y.usable,p.usable],fun i => by simp [p.height,y.height,m]⟩

end
end FastLDMI.Global.Badge
