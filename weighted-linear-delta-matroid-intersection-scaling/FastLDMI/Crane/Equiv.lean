import FastLDMI.Crane.Lower

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Crane
open Global.Finder Arms Polar Star
noncomputable section
variable {U K : Type} [Fintype U] [DecidableEq U] [Field K]
    {S : Slots U} {h i j k p : U} {B : Matrix U U K} {f g x : U → K} {q : U → ℤ} {a : ℤ}
    {w : Heavy.Problem S B f h q a} {d e : Finset U} {l : List U}
variable {r : Fin l.length → U} {t : Plan S h l r} {y z : Fin l.length} {u v : Finset (V l)}


open Gale
def Live (S : Slots U) (B : Matrix U U K) (f g : U → K) (l : List U) (r : Fin l.length → U)
    (u : Finset (V l)) :=
  Shape (hub S l) u ∧ KernelTest (form l r B) u (lift l f) (lift l g)

theorem lift_unit (l : List U) (i : U) :
    lift l (unitVec K i) = unitVec K (inl i) := by
  funext j;rcases j with j|j <;> simp [delta]

include w t

theorem go (m : S.Allowed d) (v : S.Success B f d g) :
    Live S B f g l r (encode S h l d) := by
  obtain ⟨z,n⟩ := (probe (w:=w) (t:=t) (only_down S h d) g).mpr
    ⟨initial (w:=w) m,by rw [restore (w:=w) m];exact v⟩
  exact ⟨shape (Plan.fixed (w:=w) (t:=t)) z,n⟩

theorem back (v : Live S B f g l r u) :
    S.Allowed (decode S h l u) ∧ S.Success B f (decode S h l u) g := by
  have b := ((project (w:=w) (t:=t) v.1 g).mp v.2).2
  exact ⟨⟨by rw [w.all];apply subset_univ,Drift.success_distinct b⟩,b⟩

theorem undo (b : S.Allowed d) :
    decode S h l (encode S h l d) = d := by
  rw [decode,encode,pull_sets (w:=w) (t:=t) (only_down S h d),restore (w:=w) b]

theorem reapply (v : Live S B f g l r u) :
    encode S h l (decode S h l u) = u := by
  have c := ((project (w:=w) (t:=t) v.1 g).mp v.2).1
  rw [encode,decode,closure (w:=w) (only_pull S l u) c]
  exact (packed (w:=w) (t:=t) v.1).2

theorem original (v : Live S B f g l r u) (x : U → K) :
    S.Success B f (decode S h l u) x ↔
    KernelTest (form l r B) u (lift l f) (lift l x) := by
  rw [project (w:=w) (t:=t) v.1 x,and_iff_right
    ((project (w:=w) (t:=t) v.1 g).mp v.2).1]

theorem activity (n : f p ≠ 0) (m : i ≠ p) :
    sees (hub S l) (form l r B) univ (lift l f) (unitVec K (inl i)) := by
  obtain ⟨d,m,u⟩ := detected (w:=w) n m
  have b := go (w:=w) (t:=t) m u
  rw [← lift_unit]
  exact ⟨_,subset_univ _,b.1,b.2⟩

theorem major_mem (b : S.Allowed d) (j₁ : S.hub i = h) (j₂ : i ≠ h) :
    inl i ∈ encode S h l d ↔ i ∈ d := by
  have v : S.hub i ≠ i := fun e => j₂ (e.symm.trans j₁)
  have z : i ∈ pull S l (encode S h l d) ↔ i ∈ d := by
    rw [encode,pull_sets (w:=w) (t:=t) (only_down S h d),major_down b j₁]
  rwa [pull_mem,and_iff_left v] at z

end
end FastLDMI.Crane
