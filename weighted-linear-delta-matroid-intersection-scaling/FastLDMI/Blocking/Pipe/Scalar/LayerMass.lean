import FastLDMI.Blocking.Pipe.Scalar.DuelMass

/-! Filling suppressed replies and unrolling the answer queue introduce no additional reservations. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

variable [Fintype I] [Fintype X]
    {P Q R J B₁ B₂ : Type} {m n t u : ℕ}
    {f : P → Q} {g : P → R} {h : P → J}


open MM (Result)

open Control
namespace RestorePlan
variable {δ : ℕ} {ρ : I → K} {aPlan : Plan I K} {M P₀ P₁ : Finset I}

variable {w : Zone I X K} {rs us : List (Reply I K)}

theorem fill_mass (ds : List Bool) (rs : List (Reply I K)) :
    mass (fill ds rs) ≤ mass rs := by
  induction ds generalizing rs with
  | nil => simp [fill]
  | cons b ds ih =>
    cases b
    · simpa [fill,debt] using ih rs
    cases rs with
    | nil => simp [fill]
    | cons r rs => simpa [fill] using ih rs

theorem layer_mass {d : Digest I X K} (a : LayerAnswer w d rs us) :
    mass us ≤ mass rs + 2*d.2.length := by
  obtain ⟨ps,h,rfl⟩ := a
  refine (fill_mass _ _).trans ?_
  have p := run_mass w.matrix w.T w.live w.plan.ord ps (initialState w)
  rw [h.strokes,h.answers] at p
  exact p.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (collectLoop_size w d.2)) _)

theorem leaders_debt (i : I) : debt (leaders o S x y i) ≤ 1 := by
  simp only [leaders]
  split <;> simp [debt,words]

theorem source_debt : debt (Pipe.source o S x y) ≤ 1 := by
  unfold Pipe.source
  split
  · exact Nat.zero_le _
  split <;> exact leaders_debt _

theorem source_mass (ms : List (Mail X I K)) :
    mass (sourceQueue o S ms) ≤ ms.length := by
  induction ms with
  | nil => simp [sourceQueue]
  | cons r rs ih =>
    have h := source_debt (o:=o) (S:=S) (x:=r.y) (y:=r.x)
    simp only [sourceQueue,List.map_cons,mass_cons,List.length_cons] at ih ⊢
    omega

theorem unrolled_mass {hs : List (Finset I)} {d : Dossier I X K}
    (h : Unrolled w L hs d rs) : mass rs ≤ 2*d.weight := by
  induction h with
  | @bottom L es =>
    have t := (source_mass (o:=w.plan.row) (S:=w.sources) (es.filterMap inputOf)).trans
      (List.length_filterMap_le _ _)
    simp only [Dossier.weight,List.map_nil,List.sum_nil]
    omega
  | more _ a ih =>
    have t := layer_mass a
    simp only [Dossier.add,Dossier.weight,List.map_cons,List.sum_cons] at ih ⊢
    omega

end RestorePlan

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
