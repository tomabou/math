import FastLDMI.Window.Cells.Group

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Cells
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)

open Distance Numeric Numeric.Dispatch Ferry
open Recode
variable {V U K : Type} [Fintype V] [DecidableEq V] [Field K] {v : Axis V}
  {C D H : Finset V} {m : V → V} {h i j : V}
  {P : Arbor.Input V K} {x y : Store V K} {a : V → Twig V K}
  {L M A B R J : Matrix V V K} {b : Bed V K} {t : Twig V K}
  {k n N : ℕ} {f : V → K} {l : ℤ} {q : V → ℤ}

open Scan.Machine.Code (visits)

theorem visit_count (l : List V) (f : V → ℕ) :
    visits f l = (l.map f).sum + 4*l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [visits,List.map_cons,List.sum_cons,List.length_cons,ih]
    omega

def tab (v : Axis V) (f : V → Result U) :=
  let p := Pulse.tab v (fun i => Pulse.invoke (f i))
  (⟨p.val,p.time⟩ : Result (V → U))

theorem tab_at (v : Axis V) (f : V → Result U) (i : V) :
    (tab v f).value i = (f i).value := rfl

theorem tab_cost (v : Axis V) (f : V → Result U) :
    (tab v f).cost = 4+5*v.len+∑ i, (f i).cost := by
  have e : v.indices.toFinset = univ := by ext; simp [v.contains]
  simp only [tab,Pulse.tab,visit_count,←List.sum_toFinset _ v.nodup,e,
    Pulse.invoke_time,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Nat.cast_id,
    ←v.length_eq,mul_one]
  unfold Axis.len
  omega

theorem tab_le (v : Axis V) {f : V → Result U} (h : ∀ i, (f i).cost ≤ n) :
    (tab v f).cost ≤ 4+(5+n)*v.len := by
  have k := sum_le_sum (s:=univ) (fun i _ => h i)
  rw [sum_const,nsmul_eq_mul,card_univ,←v.length_eq,Nat.cast_id,mul_comm v.len] at k
  rw [tab_cost,add_mul]
  omega

def mark (v : Axis V) (p : V → Result Bool) :=
  let q := Pulse.mask v fun i => Pulse.invoke (p i)
  (⟨q.val,q.time⟩ : Result (Finset V))

theorem mark_mem (v : Axis V) (p : V → Result Bool) (i : V) :
    i ∈ (mark v p).value ↔ (p i).value = true := Axis.mem_bits ..

theorem mark_le (v : Axis V) {p : V → Result Bool} (h : ∀ i, (p i).cost ≤ n) :
    (mark v p).cost ≤ 4+(5+n)*v.len := tab_le v h

def ifHere (C : Finset V) (f : V → Result U) (base : U) (i : V) : Result U :=
  if i ∈ C then
    let t := f i
    ⟨t.value,t.cost+steps [.read,.read,.read,.jump,.write]⟩
  else ⟨base,steps [.read,.read,.read,.jump,.write]⟩

theorem ifHere_eq (C : Finset V) (f : V → Result U) (base : U) (i : V) (h : i ∈ C) :
    (ifHere C f base i).value = (f i).value := by rw [ifHere,if_pos h]

theorem tab_if (v : Axis V) (C : Finset V) (f : V → Result U) (base : U) :
    (tab v (ifHere C f base)).cost = 4+10*v.len+∑ i ∈ C, (f i).cost := by
  have w (i : V) : (ifHere C f base i).cost = (if i ∈ C then (f i).cost else 0) + 5 := by
    rw [ifHere];split <;> rfl
  rw [tab_cost]
  simp only [w,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,←v.length_eq,Nat.cast_id,
    ←sum_filter,filter_mem_eq_inter,univ_inter]
  omega

end Cells

end
end FastLDMI.Gliding
