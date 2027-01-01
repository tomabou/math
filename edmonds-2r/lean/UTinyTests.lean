import UTinyFlags
import UMove

/-!
The uniform solver inspects only regular points of the 42-element grid.
For a scalar trial retain the proposed support. For a pair trial adjoin
the two endpoints before applying the same small translation routine.
-/
open Fintype RankTwo.Interaction
set_option autoImplicit false
namespace SymbolicRank.Uniform
open ShortProbe

variable {I F : Type} [DecidableEq I]

namespace Job

def tinyScalarDirect [Ix I] (r : Network I) (z : I → Slot) : Job Bool := do
  match ← move r z with
  | none => return false
  | some (_,h) => nz h

def tinyPairDirect [Ix I] (r : Network I) (z : I → Slot) (i j : I) :
    Job PairFlags := do
  let old ← tinyHnz r i j
  match ← move r z with
  | none => return ⟨old,false,false⟩
  | some (q,_) => tinyFlags q i j old

def tinyScalarAt (r : Network I) (z : I → Slot) (W : List I) : Job Bool :=
  letI := Ix.ofList W
  tinyScalarDirect (r.cut (support W)) (fun i => z i.val)

def tinyPairAt (r : Network I) (z : I → Slot) (W : List I) (i j : I) : Job PairFlags :=
  letI := Ix.ofList (i :: j :: W)
  tinyPairDirect (r.cut (support (i :: j :: W))) (fun k => z k.val)
    ⟨i,by simp [support]⟩ ⟨j,by simp [support]⟩

end Job

namespace Checks
variable [Field F] [DecidableEq F] [Height F] [Fintype I]
    {s : Tape F} {r : Network I} {p : Net I F} {b : ℕ} {z : I → Slot} {x : I → F}

theorem tinyScalarDirect [Ix I] (hn : card I ≤ 5) (hp : s.Net r p b) (hz : s.Vec z x b) :
    Checks s (Job.tinyScalarDirect r z) singleFee (Tiny.localHeight b)
      (fun _ ok => ok = true ↔ p.ScalarTest x) := by
  unfold Job.tinyScalarDirect
  refine (move 5 hn hp hz).bind' (d := 4) (by decide) (by unfold Tiny.localHeight; omega) ?_
  rintro t _ (_|⟨q,a⟩) result
  · exact .done (iff_of_false Bool.false_ne_true (fun h => result h.1))
  · obtain ⟨ok,_,val⟩ := result
    refine (nz val _).map ?_
    exact fun _ _ _ h => h.trans (by simp only [Net.ScalarTest,ok,true_and])

theorem tinyPairDirect [Ix I] (hn : card I ≤ 5) (hp : s.Net r p b) (hz : s.Vec z x b)
    (i j : I) :
    Checks s (Job.tinyPairDirect r z i j) singleFee (Tiny.localHeight b)
      (fun _ flags => flags.Valid p x i j) := by
  unfold Job.tinyPairDirect
  refine (tinyHnz hp i j).bind' (d := moveFee 5 + 74)
    (by decide) (by unfold Tiny.localHeight; omega) ?_
  intro t h old known
  refine (move 5 hn (hp.use h) (hz.use h)).bind' (d := 74)
    le_rfl (by unfold Tiny.localHeight; omega) ?_
  rintro u _ (_|⟨q,a⟩) result
  · exact .done (PairFlags.singular result known)
  · obtain ⟨ok,hq,_⟩ := result
    exact (tinyFlags ok known hq).mono le_rfl (by unfold Tiny.localHeight; omega)

theorem tinyScalarAt (hp : s.Net r p b) (hz : s.Vec z x b)
    (W : List I) (short : W.length ≤ 5) (on : On (support W) x) :
    Checks s (Job.tinyScalarAt r z W) singleFee (Tiny.localHeight b)
      (fun _ ok => ok = true ↔ p.ScalarTest x) := by
  classical
  letI := Ix.ofList W
  refine (tinyScalarDirect ((support_card W).trans short)
    (hp.cut (support W)) (hz.restrictTo (support W))).map ?_
  exact fun _ _ _ a => a.trans (p.cut_ScalarTest on).symm

theorem tinyPairAt (hp : s.Net r p b) (hz : s.Vec z x b)
    (W : List I) (short : W.length ≤ 3) (on : On (support W) x) (i j : I) :
    Checks s (Job.tinyPairAt r z W i j) singleFee (Tiny.localHeight b)
      (fun _ flags => flags.Valid p x i j) := by
  classical
  let T := support (i :: j :: W)
  letI := Ix.ofList (i :: j :: W)
  let a : Subtype T := ⟨i,by simp [T,support]⟩
  let d : Subtype T := ⟨j,by simp [T,support]⟩
  have sub : ∀ ⦃k⦄, support W k → T k := fun _ k =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ k)
  have le : card (Subtype T) ≤ 5 := (support_card (i :: j :: W)).trans (by
    simp only [List.length_cons]
    omega)
  refine (tinyPairDirect le (hp.cut T) (hz.restrictTo T) a d).map ?_
  exact fun _ _ _ v => PairFlags.Valid.of_cut (on.mono sub) a d v

end Checks
end SymbolicRank.Uniform
