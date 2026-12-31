import NR53.VisitFrame
import NR53.ForkCost

/-! The potential is read only in the proof. It charges every
labeled name once and every occupied basic slot once. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.HI
open Finset UMP.HI UMP.HI.Reverse UMP.HI.Config UMP.Dictionary
variable {r p N j k : ℕ} {J : Selection p} {S : Selection r}
  {F : Type} [Field F] [DecidableEq F] {M : Three.Data J S F}
variable {s t : Arena F p r N} {x y z : Vertex p r (N+1)}
  {f : UMP.HI.Fork (Vertex p r (N+1))}
variable {u : Frame F} {g : Guidebook} {d : Step2 (Vertex p r (N+1))}
  {l i : ℕ} {b : ForestData} {v : Vertex p r (N+1)}

def frameView (F : Type) [Field F] (J : Selection p) (S : Selection r) (N : ℕ) :
    View F (Frame F) J S N where
  records := Displays J S N
  rate := depth p r N
  pos := logFactor_pos _
  account a := depth p r N * spent r (span p r N) (cfg J S N) a

abbrev task (F : Type) [Field F] (J : Selection p) (S : Selection r) (N : ℕ) :=
  (frameView F J S N).task

omit [DecidableEq F] in
theorem wrap_current (q : Displays J S N s u) : (task F J S N).current s (wrap u) := by
  refine ⟨rfl,funext ?_,q⟩
  intro i
  exact Contains.arrays q.slots i

omit [DecidableEq F] in
theorem step_bound {big : Bool} (h : Pays (cfg J S N) s t l big) :
    (task F J S N).account s ≤ (task F J S N).account t ∧
    depth p r N * charge r (span p r N) l big ≤ (task F J S N).cost s t 1 := by
  let n := span p r N
  let d := depth p r N
  let a := fun s : Arena F p r N => spent r n (cfg J S N) s
  have pos : 1 ≤ charge r n l big := by unfold charge;omega
  have g : a s + charge r n l big ≤ a t + 1 := h.bound _ _
  have le : a s ≤ a t := by omega
  refine ⟨Nat.mul_le_mul_left _ le,?_⟩
  change d * charge r n l big ≤ d*1 + (d * a t - d * a s)
  rw [← Nat.mul_sub,← Nat.mul_add]
  apply Nat.mul_le_mul_left
  omega

theorem final_spent (M : Three.Data J S F) (cap : 2*p ≤ N) (sz : 2*J.card+S.card = r)
    (k : ℕ) :
    spent r (span p r N) (cfg J S N) (full M N k).state ≤
      (r+1)*span p r N + (span p r N + 1)*r := by
  have inv := stay M cap
  obtain ⟨cover,pool,_⟩ := inv.allocated (begins M N) k
    (fun t h => h.2.stock (inv.space t h) off_input) (fun _ h => h.2.pool)
    (fun y hy => (setup_lines.distinct _ hy).symm)
  apply Nat.add_le_add
  · apply Nat.mul_le_mul_left
    rw [← card_span]
    exact card_le_univ _
  · exact Nat.mul_le_mul_left _ ((occupied_size _ cover).trans
      (allot_rows M sz ⟨cover,pool⟩))

end NR53.Ordinary.HI
