import Rank2.UniformForest.Balanced
import Rank2.UniformForest.RootSweep
import Rank2.UniformForest.Attend
import Rank2.OnlineFrame.Desk
import Rank2.Forest.Renovate

/-! Canonical positions of a group in the balanced register tuple,
constructed solely from the direct owner headers. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 8192

namespace Rank2.OnlineStrips
open Forest Forest.Space Online UniformForest UniformForest.Queue OnlineFrame
variable {m p n a b c d w h : ℕ} {I J T : Type} {A B : Wire} {Y Z : Memory m p}
  {e : I → Line m} {q : T → Line m}

namespace Roots
variable (x : Layout Z)
open Numbered

abbrev Dom (x : Layout Z) := {v : Fin m // x.occupied v = true}

@[macro_inline] def build (x : Layout Z) : Run (Desk (Dom x)) := typed (fun v => x.occupied v = true)

theorem cost (x : Layout Z) :
    (build x).work ≤ 22000*limit m*(m+1) ∧ (build x).peak = 0 :=
  typed_cost _ (by change 1 ≤ 40;decide) (Fintype.card_fin m).le le_rfl

@[macro_inline] def ref (x : Layout Z) (i : Dom x) : Ref Z := x.ofRoot i.val i.property
@[simp] theorem ref_root (i : Dom x) : (ref x i).root = i.val := rfl

@[macro_inline] def key (o : Ref Z) : Dom x := ⟨o.root, by
  rw [o.ok]; exact x.here _⟩

noncomputable def equiv (x : Layout Z) : Z.nodes ≃ Dom x where
  toFun i := ⟨atRoot Z i,x.here i⟩
  invFun i := (ref x i).idx
  left_inv := x.taken
  right_inv i := Subtype.ext (ref x i).ok.symm

@[macro_inline] def book (x : Layout Z) (a : Desk (Dom x)) :
    Balanced.Layout (Ref.idx (Y:=Z)) (Renovate.order Z) := by
  letI := a.rows.number
  exact {
    stream := ⟨size (Dom x),fun i => ref x (code.symm i)⟩
    slot := fun o => (code (key x o)).val
    exact := fun i => congrArg Fin.val ((code (I:=Dom x)).apply_symm_apply i)
    respect := by
      intro i j h
      have he : key x i = key x j := Subtype.ext ((i.same j).mpr h)
      rw [he]
    listed := by
      let _ := Renovate.keys Z
      let _ : Numbered Z.nodes := ⟨size (Dom x), (equiv x).trans code⟩
      let _ : Ranked Z.nodes := ⟨fun {i j} h =>
        a.rows.ranked.less (i:=(equiv x) i) (j:=(equiv x) j) h⟩
      rw [Stream.items,List.map_ofFn]
      exact Ranked.listed Z.nodes }

theorem length_le (Z : Memory m p) : (Renovate.order Z).length ≤ m := by
  rw [(Renovate.perm_order Z).length_eq,Finset.length_toList,Finset.card_univ]
  exact (Fintype.card_le_of_injective _ (distinct_roots Z)).trans_eq (Fintype.card_fin _)
end Roots
end Rank2.OnlineStrips
