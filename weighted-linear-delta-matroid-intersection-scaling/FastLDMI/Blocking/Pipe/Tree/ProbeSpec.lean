import FastLDMI.Blocking.Pipe.Tree.Probe

/-! Exact probe behavior and absence test. -/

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

variable {X Y : Group N K} {stack list₀ : List (Group N K)}
  {g : Fin N → Fin N} {z₀ z₁ : Physical N K} {p₀ : Fin N → K} {F : TF.Book (Fin N) K n}
  {axis : Axis (Fin N)}

open Group

variable {lo hi p r₀ : ℕ} {D E : List (Zone N K)} {ll rr : List (Group N K)}
  {W : Zone N K} {z₂ : Physical N K}

namespace Group

theorem scanVia_none (h : (X.scanVia P n).value = none) :
    ∀ i < n, X.index (X.stamp+i) ∉ P := by
  induction n with
  | zero => exact fun _ e => (Nat.not_lt_zero _ e).elim
  | succ n ih =>
    simp only [scanVia] at h
    split at h
    · contradiction
    next w =>
      intro i e
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ e) with a|a
      · exact ih h i a
      rwa [a]

theorem probe_some (h : (X.probe P).value = some u) : u ∈ X.band.via ∧ u ∈ P := by
  obtain ⟨j,v,rfl,y⟩ := scanVia_some (X:=X) (P:=P) (n:=X.circuit.width) h
  exact ⟨mem_image.mpr ⟨Fin.rev ⟨j,v⟩,mem_univ _,by rw [Group.pos,Fin.rev_rev]⟩,y⟩

theorem probe_none : (X.probe P).value = none ↔ Disjoint P X.band.via := by
  constructor
  · intro h
    apply disjoint_left.mpr
    intro i w d
    obtain ⟨j,_,rfl⟩ := mem_image.mp d
    exact scanVia_none (X:=X) (P:=P) (n:=X.circuit.width) h _ (Fin.rev j).isLt w
  intro h
  cases e : (X.probe P).value with
  | none => rfl
  | some u =>
    obtain ⟨m,n⟩ := probe_some e
    exact (disjoint_left.mp h n m).elim

theorem probe_not_none (e : u ∈ X.band.via) (d : u ∈ P) :
    ∃ i, (X.probe P).value = some i :=
  Option.ne_none_iff_exists'.mp fun h => disjoint_left.mp (probe_none.mp h) d e

end Group

end
end FastLDMI.Blocking.Tree
