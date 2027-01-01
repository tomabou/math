import FastLDMI.Dune.Grow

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
variable {R₀ R₁ : List (Block V K)}

theorem Grow.unique (z : Grow v k₀ l r h q B A p H δ m R₀ t n)
    (y : Grow v k₀ l r h q B A p H δ m R₁ s n') : R₀ = R₁ ∧ t = s ∧ n = n' := by
  cases z with
  | run a b =>
    cases y with
    | run x y =>
      obtain ⟨rfl,rfl,rfl⟩ := a.same x
      obtain ⟨rfl,rfl⟩ := b.same y
      exact ⟨rfl,rfl,rfl⟩

structure Input (h q : V → V) (B : Matrix V V K) (A : Site V K) (p : V)
    (H δ : Finset V) (m : V → V) (l r : List V) (k : ℕ) : Prop where
  fielding : Fielding h q B H p l r
  calm : Calm h B A.zone
  active : Bright h B A
  mem : p ∈ A.zone
  pins : Pins h B A.zone H δ m
  zero : blank (erased δ m A.zone) A.normal
  size : r.length ≤ 2^k

def Firm (h q : V → V) (B : Matrix V V K) (A : Site V K) (p : V)
    (H δ : Finset V) (m : V → V) (l r : List V) (k : ℕ)
    (N : List (Block V K)) (t : Finset V) :=
  ∃ P, Coast.Plan h q B A p H l r P t ∧ Prepared q B univ δ m (Tree.port k) N P

theorem run (v : Axis V) (k : ℕ) (x : Input h q B A p H δ m l r k) :
    ∃ N t n, Grow v k l r h q B A p H δ m N t n ∧
      Firm h q B A p H δ m l r k N t ∧ n ≤ fee k * (v.len+1)*(r.length+1) := by
  obtain ⟨P,t,n,w,y,b,c⟩ := ramp v k x.fielding x.calm x.active x.mem x.size
  obtain ⟨N,j,u,l,a⟩ := grow v k b y x.pins x.size
  obtain ⟨_,r',_⟩ := Spoke.sizes x.fielding.row v
  refine ⟨_,_,_,.run w u,l,?_⟩
  have r₁ : r.length ≤ v.len := by rw [r',Axis.length_eq];exact card_le_univ _
  refine (Nat.add_le_add_right (Nat.add_le_add c a) _).trans ?_
  simp only [fee,steps,List.length_cons,List.length_nil]
  have u₁ := Nat.mul_le_mul_left (Tree.work k k+14) (Nat.mul_le_mul_right (r.length+1)
    (Nat.succ_le_succ r₁))
  simp only [Nat.succ_eq_add_one] at u₁
  ring_nf at u₁ ⊢;omega

omit [DecidableEq K] in
theorem Firm.size (b : Firm h q B A p H δ m l r k₀ R₀ t) :
    TF.width (flat R₀) + t.card ≤ r.length := by
  obtain ⟨_,p,q⟩ := b
  rw [q.width_eq (trim p)]
  exact width p


end
end FastLDMI.Dune
