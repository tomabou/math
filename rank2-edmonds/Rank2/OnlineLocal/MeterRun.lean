import Rank2.OnlineLocal.MeterRoots

/-! Online implementation of the potential. All lookups are vertex
indices into the saved vector, with no search for the node type. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Layers
open UniformForest Online
variable {m p : ℕ}

def potential (u : Saved m p) : Run ℕ :=
  let a := tally u.active
  let b := tally u.root
  let c := tally (marked u)
  let d := tally u.frozen
  let e := layers u
  ⟨4*(m-a.val)+2*b.val+c.val+(m-d.val)+e.val,
   a.work+b.work+c.work+d.work+e.work+64,
   max a.peak (max b.peak (max c.peak (max d.peak e.peak)))⟩

theorem potential_ok (u : Saved m p) :
    (potential u).val = u.model.potential ∧
    Charge (potential u) (2048*(m+Fintype.card u.model.nodes*m+1)) := by
  obtain ⟨he,hw,hp⟩ := layers_ok u
  refine ⟨?_,?_,?_⟩ <;>
    simp only [potential,(tally_ok _).1,(tally_ok _).2.1,(tally_ok _).2.2,he,hp,max_self]
  · rw [root_count,marked_count,show u.active = u.model.forest.active from funext u.active_eq,
      show u.frozen = u.model.frozen from funext u.frozen_eq]
    rfl
  omega

def eval (W : Wire) (u : Saved m p) :
    EC (Local.History.Meter.potential (W:=W) u.model) 2048 0 where
  run _ _ := potential u
  ok := by
    intro K _ _ N h x y _
    obtain ⟨hl,hp⟩ := potential_floor h y u.model
    obtain ⟨hv,hw,hq⟩ := potential_ok u
    refine ⟨hv.trans (potential_val h y _).symm,hq.trans hp.symm,?_⟩
    apply hw.trans
    rw [Nat.add_zero]
    apply (Nat.mul_le_mul_left _ hl).trans
    apply Nat.le_mul_of_pos_right
    exact lt_of_lt_of_le (by decide) (rate_large _)
  same := fun _ _ _ => ⟨rfl,rfl⟩

end Rank2.OnlineLocal.Layers
