import Rank2.Jet.Single

/-! Two independent first-order scans. The second supplies the order
test only. The first also supplies the leading entry. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

open History
variable {α β γ : Fin 2} {g : Gauge K} {h h' : ℕ} {l l' : Log m K} {H : Flat m K}
  {C : Route m} {t : Eqn m K} {o : Policy m} {U₀ : Cover m}

namespace Sweep
open Finset
open scoped Classical
variable {σ : Equiv.Perm (Line m)} {u₀ : Cover m}

open Internal Code Large Large.Flow
variable {θ : Line m → Bool} {b₁ b₂ b₃ t₁ t₂ t₃ : ℕ} {W : Wire}

variable [DecidableEq K] {u₀' : Dom S → K} 

variable {N t : ℕ} {δ : Fin 2}

variable {φ : Line m → Bool} {z₁ z₂ : Peak} {c₀ : Peak × Peak}



abbrev Duo (m : ℕ) := Both (Base m) (Base m)
def duo (B : Mid m K) (x y : Fin m → K) (u : T → K) : Duo m K := ((B,x,u),B,y,u)

def twin (S U : Area m) (θ φ : T → Bool) (N : ℕ) (e : T) :
    Flow (Duo m) Scalar (Peak × Peak) :=
  ((single S θ N e.1 e.2).left (Base m)).bind fun a =>
    ((single U φ N e.1 e.2).right Scalar).bind fun b => exec .fst (a,b)

structure BothSeen (B : Mid m K) (x y : Fin m → K) (a b : T → K)
    (i : Fin m) (N : ℕ) (p : Peak × Peak) : Prop where
  left : Seen B x a i N p.1
  right : Seen B y b i N p.2

theorem twin_ok (ha : Ready g h B x u) (hb : Ready g h B y u)
    (hx : Within S x) (hy : Within U y) (θ φ : T → Bool) (N : ℕ) (e : T)
    (hq : 2*(S.card+1) ≤ q) (hq' : 2*(U.card+1) ≤ q) :
    ∃ pair, BothSeen B x y (Lens.chooseRow θ u) (Lens.chooseRow φ u) e.1 N pair ∧
      height g (entry B x (Lens.chooseRow θ u) e.1 e.2 pair.1) ≤ guardH q N h ∧
      Holds (twin S U θ φ N e) (height g) (duo B x y u)
        (entry B x (Lens.chooseRow θ u) e.1 e.2 pair.1)
        pair (2*fee q N) (guardH q N h) := by
  obtain ⟨a,hs,hu,ht⟩ := single_ok ha hx θ N e.1 e.2 hq
  obtain ⟨b,hs',_,ht'⟩ := single_ok hb hy φ N e.1 e.2 hq'
  let v := entry B x (Lens.chooseRow θ u) e.1 e.2 a
  let v' := entry B y (Lens.chooseRow φ u) e.1 e.2 b
  have hp : Meets ((.fst : Code (Both Scalar Scalar) Scalar).run (height g) (v,v')) v 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  refine ⟨(a,b),⟨hs,hs'⟩,hu,?_⟩
  unfold twin
  exact ((ht.left (C:=Base m) (B,y,u)).bind
      ((ht'.right (C:=Scalar) v).bind (exec_spec hp (a,b)))).weaken (by omega) (by omega)

def atOrder (p : ℕ) : Peak → Bool
  | none => false
  | some (q,_) => decide (p = q)

omit [DecidableEq K] in
theorem correctOrder (hs : Seen B x a i N z₁) (hp : p < N) :
    atOrder p z₁ = true ↔ Lead B x a i p := by
  rw [later hs hp]
  rcases z₁ with _|⟨q,α⟩
  · simp [atOrder]
  simp [atOrder,eq_comm]

omit [DecidableEq K] in
theorem correct_entry (hp : atOrder p z₁ = true) (B : Mid m K) (x : Fin m → K)
    (a : T → K) (e : T) : entry B x a e.1 e.2 z₁ = jet B x a p e := by
  rcases z₁ with _|⟨q,α⟩
  · contradiction
  simp only [atOrder,decide_eq_true_eq] at hp
  subst q
  rfl

end Sweep
end Rank2.Local

