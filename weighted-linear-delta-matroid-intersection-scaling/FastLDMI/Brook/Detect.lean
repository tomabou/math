import FastLDMI.Brook.Correct

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Brook
open Arms Polar Gale Coast Arms.TJ Shoal Crag Reef
open Global.Finder
noncomputable section

variable {U V K : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Field K]
    {h q m : V → V} {B : Matrix V V K} {s t H δ : Finset V} {Q : V → ℤ}
    {f g x y : V → K} {A : Site V K} {p u : V} {l : List V}
    {d : Axis V} {n c k j : ℕ} {i i' : Fin n} {P R L : List (Fin n)}
    {F : TF.Book V K n} {o : TJ.Extended.Reply V K}
    {ι : U → V} {π : V → U} {price : U → ℤ} {S : Slots U}
    {k₀ p₀ i₀ : U} {x₀ : U → K}
    {e₀ : Fen.Frame δ ι π} {y₀ : ∀ i, Q (ι i) = price i}
    {b₀ : Colors B univ Q} {a₀ : Mono A.zone Q A.normal}

variable {w : Built h q B A H δ m F o c}

variable [DecidableEq K]


open Pulse

def same (i : ℕ) (x : Option ℕ) :=
  Pulse.cases x (fun _ => ref false) fun j => do
    let u ← le i j
    test u (fun _ => le j i) (fun _ => ref false)

theorem same_ok (i : ℕ) (x : Option ℕ) :
    ((same i x).val ↔ x = some i) ∧ (same i x).time ≤ 13 := by
  cases x with
  | none => simp [same,Pulse.cases]
  | some j =>
    simp only [same,Pulse.cases,bind_val,bind_time,test_val,test_time,le,ref_time,ref_val,
      decide_eq_true_eq,Option.some.injEq]
    by_cases h : i ≤ j <;> simp [h] <;> omega

def testAxis (δ : Finset V) (m : V → V) (A : Site V K) (o : TJ.Extended.Reply V K)
    (i : ℕ) (u : V) := do
  let D ← bit δ u
  let Z ← ref A.zone
  let y ← bit Z u
  let j ← Pulse.read m u
  let k ← bit Z j
  let r ← ref A.normal
  let v ← Pulse.read r u
  let b ← fzero v
  let l ← ref o.label
  let x ← Pulse.read l u
  test y (fun _ =>
    test D (fun _ =>
      test k (fun _ => ref false) (fun _ =>
        test b (fun _ => same i x) (fun _ => ref false))) (fun _ => ref false)) (fun _ => ref false)

theorem tested (δ : Finset V) (m : V → V) (A : Site V K) (o : TJ.Extended.Reply V K)
    (i : ℕ) (u : V) :
    ((testAxis δ m A o i u).val ↔ exposed δ m A u ∧ o.label u = some i) ∧
    (testAxis δ m A o i u).time ≤ 60 := by
  have y := same_ok i (o.label u)
  simp only [testAxis,bind_val,bind_time,bit,ref_val,ref_time,Pulse.read,fzero,
    test_val,test_time,exposed,decide_eq_true_eq]
  constructor
  · split_ifs <;> simp_all only [and_self,true_and,false_and,and_false,not_false_eq_true,
      Bool.false_eq_true,iff_self,not_true_eq_false,y]
  split_ifs <;> omega


end
end FastLDMI.Brook
