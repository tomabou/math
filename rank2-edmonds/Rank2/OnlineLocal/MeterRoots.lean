import Rank2.OnlineLocal.MeterCode
import Rank2.OnlineLocal.MeterSum

/-! Replace the hidden type of trees by their distinct root
vertices. A nested scan runs only at a root, so it is charged
against the old tally of the same tree. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Layers
open UniformForest
open Forest (count)
variable {m p : ℕ}

theorem roots (u : Saved m p) (f : Fin m → ℕ) :
    (∑ r, if u.root r then f r else 0) = ∑ i, f (u.model.forest.tree i).root := by
  classical
  let g := fun i : u.model.nodes => (u.model.forest.tree i).root
  have he : Finset.univ.filter (fun r => u.root r = true) =
      (Finset.univ.image g : Finset (Fin m)) := by
    ext r
    simp [g,u.root_iff]
  rw [←Finset.sum_filter,he,Finset.sum_image (u.distinct.injOn)]

theorem root_count (u : Saved m p) : count u.root = Fintype.card u.model.nodes := by
  rw [show count u.root = Forest.Charge.number u.root from rfl,←Forest.Charge.sum_unit]
  simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,Forest.Charge.unit]
    using roots u (fun _ => 1)

def marked (u : Saved m p) (r : Fin m) := u.root r && u.selected r

theorem marked_count (u : Saved m p) :
    count (marked u) = Forest.Charge.number u.model.forest.selected := by
  rw [show count (marked u) = Forest.Charge.number (marked u) from rfl,
    ←Forest.Charge.sum_unit,←Forest.Charge.sum_unit]
  have hh := roots u (fun r => Forest.Charge.unit (u.selected r))
  simp only [u.selected_eq] at hh
  rw [← hh]
  apply Finset.sum_congr rfl
  intro i _
  cases hr : u.root i <;> simp [marked,hr,Forest.Charge.unit]

theorem weighted (u : Saved m p) :
    (∑ r, if u.root r then
      count (u.part r) * Nat.log 2 (count (u.part r)) else 0) =
      ∑ j, Local.History.Meter.value u.model j := by
  rw [roots u (fun r => count (u.part r) * Nat.log 2 (count (u.part r)))]
  apply Finset.sum_congr rfl
  intro i _
  have he : u.part (u.model.forest.tree i).root = u.model.forest.set i := funext (u.part_eq i)
  rw [he,Local.History.Meter.value,Local.History.Meter.mass,←Finset.sum_filter,
    Finset.sum_const,smul_eq_mul]
  rfl

def weight (u : Saved m p) (r : Fin m) : Run ℕ :=
  if u.root r then
    let a := tally (u.part r)
    let b := binary a.val
    ⟨a.val*b.val,a.work+b.work+24,max a.peak b.peak⟩
  else .step 0 12

theorem weight_ok (u : Saved m p) (r : Fin m) :
    (weight u r).val =
      (if u.root r then count (u.part r)*Nat.log 2 (count (u.part r)) else 0) ∧
    (weight u r).work ≤ (if u.root r then 1024*m else 0)+12 ∧
    (weight u r).peak = 0 := by
  unfold weight
  split
  · obtain ⟨hv,hw,hp⟩ := tally_ok (u.part r)
    obtain ⟨hb,ht,hq⟩ := binary_ok (count (u.part r))
    simp only [hv,hw,hp,hb,hq,max_self,true_and,and_true]
    have ha := Forest.Charge.count_le (u.part r)
    have := Nat.log_le_self 2 (count (u.part r)+1)
    have := Nat.zero_lt_of_lt r.isLt
    unfold price Sparse.levels at ht
    omega
  exact ⟨rfl,le_rfl,rfl⟩

def layers (u : Saved m p) : Run ℕ :=
  let a := binary m
  let b := gather (weight u)
  ⟨m*a.val-b.val,a.work+b.work+16,max a.peak b.peak⟩

theorem layers_ok (u : Saved m p) :
    (layers u).val = ∑ i, (Nat.log 2 m - u.model.level i) ∧
    Charge (layers u) (1024*(m+Fintype.card u.model.nodes*m+1)) := by
  obtain ⟨hv,hw,hp⟩ := gather_ok (weight u) (fun i => (weight_ok u i).2.2)
  obtain ⟨ha,hb,hc⟩ := binary_ok m
  have ht := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (weight_ok u i).2.1)
  rw [Finset.sum_add_distrib,roots u (fun _ => 1024*m), Finset.sum_const,Finset.sum_const,
    Finset.card_univ,Finset.card_univ,Fintype.card_fin,smul_eq_mul,smul_eq_mul] at ht
  rw [Nat.mul_left_comm] at ht
  have := Nat.log_le_self 2 (m+1)
  unfold price Sparse.levels at hb
  simp only [(weight_ok _ _).1,weighted] at hv
  refine ⟨?_,?_,?_⟩ <;> simp only [layers,hv,ha,hw,hp,hc,max_self,Local.History.Meter.gap]
  omega

end Rank2.OnlineLocal.Layers
