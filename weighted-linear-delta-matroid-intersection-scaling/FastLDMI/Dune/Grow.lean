import FastLDMI.Dune.Ramp

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Dune
open Arms Polar Port Gale Coast Arms.TJ
open Arms.Portal
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q m : V → V} {B : Matrix V V K} {s t u d H δ : Finset V}
    {f g a b x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R N : List (Site V K)} {p : V}

variable {l r : List V} {k₀ n n' n₁ n₂ : ℕ} {v : Axis V}
open Coordinates Dag Scalar

variable [DecidableEq K]


open Loom
variable {R₀ : List (Block V K)}
omit [DecidableEq K] in
theorem trim (z : Coast.Plan h q B A p H l r P t) :
    March q B (A.zone \ (H ∪ t)) P ∅ := by
  simpa using z.route.lane.trim (u:=H ∪ t) Subset.rfl

omit [DecidableEq K] in
theorem width (z : Coast.Plan h q B A p H l r P t) :
    (A.zone \ (H ∪ t)).card + t.card ≤ r.length := by
  have d := z.length
  have y := (Coast.total z.route.lane.journey).1
  have f := card_sdiff_add_card_eq_card z.sub
  omega

theorem grow (v : Axis V) (k : ℕ)
    (z : Coast.Plan h q B A p H l r P t) (e : Tinted B P)
    (u : Pins h B A.zone H δ m) (g : r.length ≤ 2^k) :
    ∃ N n, Tree.Forest v q B k δ m P N n ∧
    (∃ L, Coast.Plan h q B A p H l r L t ∧ Prepared q B univ δ m (Tree.port k) N L) ∧
    n ≤ (Tree.work k k+14)*(r.length+1)^2 := by
  have a : ∀ X ∈ P, Seed.Child q B univ δ m X :=
    fun X w => ⟨z.ordinary u w,e _ w⟩
  obtain ⟨N,n,h,j,b⟩ := Tree.woods (d:=v) (b:=k) (k:=k) (trim z)
    (subset_univ _) a (fun X t => Tree.done _ (a _ t).input ((z.small t).trans g) le_rfl)
  refine ⟨_,_,h,⟨_,z.rotate _ (fun X w => (Coat.pivot_ok (a _ w).input v).1),j⟩,?_⟩
  have s := Nat.le_of_add_right_le (width z)
  have o := Nat.mul_le_mul_left (Tree.work k k) (Nat.pow_le_pow_left
    (s.trans (Nat.le_succ _)) 2)
  nlinarith

def fee (k : ℕ) := rate k + Tree.work k k + 30

inductive Grow (v : Axis V) (k : ℕ) (l r : List V) (h q : V → V)
    (B : Matrix V V K) (A : Site V K) (p : V) (H δ : Finset V) (m : V → V) :
    List (Block V K) → Finset V → ℕ → Prop
  | run {P t N a b} : Draft v k l r h q B A p H P t a →
    Tree.Forest v q B k δ m P N b →
    Grow v k l r h q B A p H δ m N t
      (a+b+steps [.read,.read,.jump,.read,.read,.read,.read,.jump,.write,.write])


end
end FastLDMI.Dune
