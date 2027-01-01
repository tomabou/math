import FastLDMI.Window.Cells.Cross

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

def vector (v : Axis V) (s : V → U) :=
  tab v fun i => ⟨s i,steps [
      .read,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,
      .read,.jump,.read,.read,.read,.write]⟩

theorem vector_eq (v : Axis V) (s : V → U) : (vector v s).value = s := rfl

theorem vector_cost (v : Axis V) (s : V → U) :
    (vector v s).cost ≤ 4+21*v.len := tab_le (n:=16) v (fun _ => le_rfl)

def dense (v : Axis V) (A : Matrix V V K) (i : V) :=
  tab v fun j => ⟨A i j,steps [
      .read,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,
      .read,.jump,.read,.read,.read,.jump,.read,.read,.read,.jump,
      .read,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,
      .read,.write]⟩

def rows (v : Axis V) (C : Finset V) (A : Matrix V V K) : Result (Matrix V V K) :=
  let z := zeroes v K
  let o := tab v (ifHere C (dense v A) z.value)
  ⟨Matrix.of o.value,z.cost+o.cost+steps [.read,.read,.read,.read,.read,.read,.write,.write]⟩

theorem rows_at (v : Axis V) (A : Matrix V V K) (k : i ∈ C) (j : V) :
    (rows v C A).value i j = A i j :=
  congrFun (ifHere_eq _ _ _ _ k) j

theorem rows_eq (v : Axis V) (A : Matrix V V K) : (rows v univ A).value = A :=
  Matrix.ext fun i j => rows_at v A (mem_univ i) j

theorem rows_time (v : Axis V) (C : Finset V) (A : Matrix V V K) :
    (rows v C A).cost ≤ 40*(v.len+1)*(C.card+1) := by
  have c := zeroes_cost v K
  have d (i : V) : (dense v A i).cost ≤ 4+37*v.len :=
    tab_le (n:=32) v (fun _ => le_rfl)
  have z := sum_le_sum (s:=C) (fun i _ => d i)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at z
  change (zeroes v K).cost + (tab v (ifHere C (dense v A) (zeroes v K).value)).cost + 8 ≤ _
  rw [tab_if]
  ring_nf at z ⊢
  omega

def copyBed (v : Axis V) (b : Bed V K) :=
  let m := vector v b.m
  let q := vector v b.q
  let r := rows v univ b.B
  (⟨⟨m.value,q.value,r.value⟩,m.cost+q.cost+r.cost+
    steps [
      .read,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,
      .read,.read,.read,.read,.write,.write]⟩ : Result (Bed V K))

theorem copyBed_ok (v : Axis V) (b : Bed V K) :
    (copyBed v b).value = b ∧ (copyBed v b).cost ≤ 120*(v.len+1)^2 := by
  refine ⟨by simp only [copyBed,vector_eq,rows_eq],?_⟩
  change (vector v b.m).cost+(vector v b.q).cost+(rows v univ b.B).cost+16 ≤ _
  have c := vector_cost v b.m
  have d := vector_cost v b.q
  have r := rows_time v univ b.B
  rw [card_univ,←v.length_eq] at r
  ring_nf at r ⊢
  omega

def onPair (v : Axis V) (C : Finset V) (R J : Matrix V V K) : Result (Twig V K) :=
  let a := rows v C R
  let b := rows v C J
  ⟨.pair a.value b.value,a.cost+b.cost+steps [
      .read,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,
      .read,.read,.read,.read,.write,.write]⟩

theorem onPair_ok (v : Axis V) (p : Arbor.Pair P (· ∈ C) h q L R J) :
    Arbor.Real P (· ∈ C) h q L (onPair v C R J).value ∧
    Tier.Clipped n .empty (· ∈ C) h (onPair v C R J).value ∧
    (onPair v C R J).cost ≤ 300*(v.len+1) := by
  refine ⟨.pair ⟨p.two,p.ne,p.returnTo,p.parity,p.amount,?_,p.unit,?_,?_⟩,.pair,?_⟩
  · intro i j w z
    rw [rows_at v R w]; exact p.read _ _ w z
  · intro E _ _ e s
    rw [show (rows v C J).value.submatrix e e = J.submatrix e e from
      Matrix.ext fun i j => rows_at v J (s.mem i) _]
    exact p.contact s
  · intro i j w z
    rw [rows_at v J w]; exact p.price _ _ w z
  have t₀ : C = {h,P.mate h} := by ext;simp [p.two]
  have r := rows_time v C R
  have a := rows_time v C J
  change (rows v C R).cost+(rows v C J).cost+16 ≤ _
  rw [t₀,card_pair p.ne] at r a;rw [t₀]
  omega

end Cells

end
end FastLDMI.Gliding
