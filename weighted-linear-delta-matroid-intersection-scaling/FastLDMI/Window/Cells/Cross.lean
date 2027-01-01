import FastLDMI.Window.Cells.Write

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

def row (A : Matrix V V K) (m : V → V) (l : V → List V) (init : V → K)
    (i : V) : Result (V → K) :=
  let r := copy A i init (l (m i))
  ⟨r.value,r.cost+steps [
      .read,.read,.read,.jump,.read,.read,.read,.read,.read,.read,
      .read,.write]⟩

def zeroes (v : Axis V) (K : Type) [Zero K] : Result (V → K) :=
  tab v fun _ => ⟨0,steps [.read,.write]⟩

theorem zeroes_cost (v : Axis V) (K : Type) [Zero K] :
    (zeroes v K).cost ≤ 4+7*v.len :=
  tab_le (n:=2) v (fun _ => le_rfl)

def cross (v : Axis V) (C : Finset V) (m : V → V) (A : Matrix V V K) :=
  let h := heads v C m
  let l := tab v (ifHere h.value (fun z => complement C m z v.indices) [])
  let t := zeroes v K
  let p := tab v (ifHere C (row A m l.value t.value) t.value)
  (⟨Matrix.of (fun i => guard C m i (p.value i)),
    h.cost+l.cost+t.cost+p.cost+steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.write,.write,
      .write,.write]⟩ :
    Result (Matrix V V K))

theorem cross_on (v : Axis V) (p : Surface P (· ∈ C) b L)
    (h : i ∈ C) (k : j ∈ C) : (cross v C b.m b.B).value i j = b.B i j := by
  simp only [cross,heads_val]
  change guard C b.m i (ifHere C (row b.B b.m (lists v C b.m).value
    (zeroes v K).value) (zeroes v K).value i).value j = _
  rw [ifHere_eq _ _ _ _ h,guard]
  by_cases w : b.m j = b.m i
  · simp [w,p.between h k w.symm]
  rw [if_pos ⟨h,k,w⟩]
  unfold row
  apply copy_on
  rw [lists_at v C b.m _ (roots p _ h),(complement_list ..).1]
  simp [v.contains,k,w]

theorem cross_time (v : Axis V) (q : Partition C m) (A : Matrix V V K) :
    (cross v C m A).cost + 32*(∑ h ∈ hubs C m, (area C m h).card^2) ≤
    100*(v.len+1)*(1+(hubs C m).card)+32*C.card^2 := by
  have r₀ (i) (h : i ∈ C) : (row A m (lists v C m).value (zeroes v K).value i).cost =
      4 + 32*(other C m (m i)).card + 12 := by
    change (copy A i _ ((lists v C m).value (m i))).cost+12 = _
    rw [copy_time,lists_at v C m _ (q _ h),complement_size]
  simp only [cross,heads_val]
  change (heads v C m).cost + (lists v C m).cost + (zeroes v K).cost +
    (tab v (ifHere C (row A m (lists v C m).value (zeroes v K).value)
      (zeroes v K).value)).cost+32+_ ≤ _
  rw [tab_if v C,sum_congr rfl r₀,lists_time,sum_add_distrib,sum_add_distrib,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,←mul_sum]
  have d := square q
  have a := heads_cost v C m
  have b := zeroes_cost v K
  have p := card_le_univ C
  rw [←v.length_eq] at p
  simp only [Nat.cast_id]
  ring_nf
  omega

end Cells

end
end FastLDMI.Gliding
