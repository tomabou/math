import NR15.Tier.UcExit
import NR15.Tier.SrTourBill
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen.Dual.Forecast.Sprint
open NR15.Radius NR15.Chamber
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Observed
open Front Phys Classical Finset
open Postorder.Split Contacts.Remap Branched.Refill Old Sparse
variable {F : Type} [Field F] [DecidableEq F] {n a b : ℕ}
  {ι : Type*} {time : ι → ℝ} {n₀ a₀ b₀ : ι → ℕ}
  {x₀ : ι → Sparse.Input F} {v₀ : ι → Camp F} {u₀ : ι → Sparse.Stage F}
  {s₁ : ι → ℕ → Camp F} {t₁ : ι → ℕ → ℕ}
set_option maxHeartbeats 1200000


theorem paced_tour {e₀ : ι → ℕ} (x : ι → Sparse.Input F)
    (s : ∀ i, Tour (n₀ i) (a₀ i) (x i) (u₀ i) (b₀ i))
    (v : ∀ i, b₀ i ≤ hours (a₀ i) (e₀ i)) (p : ∀ i, 0 < n₀ i) :
    Paced F x u₀ (fun i => money (n₀ i) (a₀ i) (e₀ i)) (fun i => logFactor (n₀ i)) := by
  let T := fun i => money (n₀ i) (a₀ i) (e₀ i)
  let Q := fun i => logFactor (n₀ i)
  have b : Budget T := fun _ => enough ..
  have l (i) : (n₀ i:ℝ) ≤ T i :=
    (area_room _ _).2.1.trans ((area_le _ _).trans ((room _ _ _).trans (distance_le _ (v i))))
  choose u t r h m q using fun i => (s i).path
  have y := Paced.input (F:=F) (a:=x) (T:=T) (Q:=Q)
  have a := ((paid_path x (fun i => (s i).shape) (fun i => (s i).size) r h m).mono
    (fun i => distance_le _ (v i))).paced Q
  have f : Fixed F (fun x : Sparse.Input F => decide (x.limit = 0)) := by circuit
  refine (Paced.choose (b:=u₀) (d:=u₀) b ((f.paid x b).paced Q) ?_ ?_).congr
    (fun i => by simp)
  · refine (((paid_entry x (fun i => (s i).size) b l).paced Q).pull Subtype.val).congr ?_
    intro i
    exact ((q i).resolve_right
      (fun a => Nat.ne_of_gt a.1 (of_decide_eq_true i.property))).2.symm
  let E := {i // decide ((x i).limit = 0) = false}
  choose z e k g w last using fun i : E =>
    ((q i).resolve_left (fun a => (of_decide_eq_false i.property) a.1)).2
  have dim (i : E) : Glaze.Uniform (n₀ i) (a₀ i) (z i) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,d,eq⟩ := last i
    letI : NeZero (n₀ i) := ⟨(p i).ne'⟩
    rw [eq]
    exact Glaze.uniform d
  have d (i) : Vault.rounds (u i (x i).limit).2 ≤ 2*b₀ i := by
    letI : NeZero (n₀ i) := ⟨(p i).ne'⟩
    rw [m i]; exact rounds_le (r i) (h i)
  have c := (a.snd.fst.pull (fun i : E => i.val)).congr (fun i => congrArg (fun z : Cabinet F => z.1) (k i))
  have l := ((y.fst.fst.fst.snd.pair y.snd.fst).pull (fun i : E => i.val))
  have j := (a.snd.snd.pull (fun i : E => i.val))
  exact ((l.fst.pair (l.snd.pair (c.pair j))).seq
    (recovered _ _ _ g (fun i => d i) (fun i => v i) (fun i => p i) e dim)).congr
      (fun i => (w i).symm)

end NR15.Small.Screen.Dual.Forecast.Sprint
