import UMP.WallBandsMass

/-! # A port determines both directions of every numerical lookup

The test position has its own name. No equality of a child's different
physical successors is needed. -/
namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Records Records.Plan Shell.Chain Stream.Bands
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [DecidableEq F] {n r N : ℕ} {s : UMP.Selection n}
    {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {H : Wall n r N} {prev : Cache n r N F} {ps : List (Frozen.Pivot (Node n r N))}
    {k : ℕ}
variable {A : PairMatrix F r n} {x y : Node n r N}
    {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}

section
variable (s Z t j H prev)

def foldKey (u : PointAt s Z t j H prev) : Option (Records.Port n r N F) :=
  if u = Probe.test _ then none else some (cell s Z t j H prev 0 u)

end

theorem foldKey_same (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev) :
    let M := ordinaryTable s Z t j H (ds.map Step2.pivot) (table s Z t j H prev)
    ∀ u v, foldKey s Z t j H prev u = foldKey s Z t j H prev v →
       ∀ z, M u z = M v z ∧ M z u = M z v := by
  intro M u v eq z
  by_cases hu : u = Probe.test _
  · have hv : v = Probe.test _ := by simpa [foldKey,hu] using eq.symm
    rw [hu,hv]
    exact ⟨rfl,rfl⟩
  have hv : v ≠ Probe.test _ := by
    intro e
    simp [foldKey,hu,e] at eq
  have key : cell s Z t j H prev 0 u = cell s Z t j H prev 0 v := by
    simpa only [foldKey,ite_eq_right hu,ite_eq_right hv,Option.some.injEq] using eq
  unfold M
  rw [ordinaryTable_eq _ _ _ _ _ _ _ 0]
  have c := replace_port (β := 0) h good bound hit cut valid hu hv key z
  refine ⟨?_,c⟩
  rw [expanded_skew _ _ _ _ _ _ _ _ _ u z,expanded_skew _ _ _ _ _ _ _ _ _ v z,c]

end UMP.HI.PhaseLink.Reduced.Static.Join
