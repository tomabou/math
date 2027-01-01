import FastLDMI.Blocking.Pipe.Tree.PatchAlt

/-! Congruence of a surveyed residue under changes outside its interior square. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
  {θ : MM.Kernels} {u v : Fin N} {A B : Sq K N} {S P T R U H : Finset (Fin N)}

namespace Patch
variable {f : Fin m → Fin N} {u₀ : Square m K} {xs : List (Physical.Stroke N K)}
  {w₀ : Flags N} {z₀ : Physical N K} {b₀ : Physical.Packet K N}

open Arms.Restore
variable {g : Fin N → Fin N} {X : Arms.Site (Fin N) K} {p₀ : Fin N → K}
  {axis : Axis (Fin N)} {G₀ : Sq K N}

theorem mv_eq (e : Arms.Agree A B S) (i : Fin N) (m : i ∈ S) (d : Supp S p₀) :
    (A *ᵥ p₀) i = (B *ᵥ p₀) i := by
  change A i ⬝ᵥ p₀ = B i ⬝ᵥ p₀
  rw [dotProduct_comm,dotProduct_comm (B i)]
  exact Arms.support_dot d (e i m)

theorem survey_congr (e : Arms.Agree A B (X.zone \ P)) (y : Alt B)
    (w : Surveyed g A P X p₀ R) : Surveyed g B P X p₀ R := by
  obtain ⟨I,Z,Q,l,q⟩ := w
  refine ⟨I,Z,Q,⟨⟨l.clean.congr y e,l.sub,fun i m =>
    (l.active i m).congr (e.sub (l.sub i m)),l.disjoint,?_⟩,l.source,l.off,?_,?_⟩,q⟩
  · intro i m j n d v r k u
    have p := r.1.mono (l.sub i m)
    rw [←mv_eq e k (l.sub j n u) p,←mv_eq e _ (l.sub j n (l.active j n).mem) p]
    exact l.orth i m j n d v r k u
  · intro j t d i m v r
    rw [←mv_eq e j t (r.1.mono (l.sub i m))]
    exact l.vanish j t d i m v r
  intro r
  rw [←l.exact]
  exact ⟨fun h => hit_congr h e.symm (fun _ _ => ⟨rfl,rfl⟩),
    fun h => hit_congr h e (fun _ _ => ⟨rfl,rfl⟩)⟩

end Patch

end
end FastLDMI.Blocking.Tree
