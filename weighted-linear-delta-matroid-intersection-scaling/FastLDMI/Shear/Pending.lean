import FastLDMI.Shear.Order

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Shear
open Arbor Polar Unroll Isle Small Shade Veil
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype W] [DecidableEq W]
  {C D J : Finset V} {P Q : Input V K} {i j h : V} {L M N : Matrix V V K}
  {x y : Store V K} {z : Answer V K} {o : Event V K} {r s : List (Event V K)}
  {X Y : Stripe V K} {t n B c k : ℕ} {f : V → K} {φ : Finset V → Bool} 
  {A : Matrix V W K} {E : Matrix W V K} {l : List V} {b : Bool}

abbrev Term (V W K : Type) := (W → K) × (V → K)

def piece (v : Term V W K) := Matrix.of fun i j => v.1 i * v.2 j

def effects (l : List (Term V W K)) := (l.map piece).sum

@[simp] theorem effects_nil : effects (V:=V) (W:=W) (K:=K) [] = 0 := rfl

@[simp] theorem effects_cons (v : Term V W K) (l : List (Term V W K)) :
    effects (v::l) = piece v + effects l := rfl

def change (f : V → K) (L : Matrix V V K) (j : V) := ∑ i, f i * L i j

theorem changed (h : V) (f : V → K) (L : Matrix V V K) (A : Matrix V W K) :
    Aᵀ * (add h f * L) = Aᵀ * L + piece (A h,change f L) := by
  ext i j
  rw [← Matrix.mul_assoc,Matrix.mul_apply,add_apply,Matrix.mul_apply]
  simp only [right,transpose_apply,piece,of_apply,change]
  simp_rw [add_mul,sum_add_distrib,Finset.mul_sum,mul_assoc]

abbrev Packet (V W K : Type) := Matrix V W K × List (Term V W K) × Matrix V V K

structure Fits (C : Finset V) (A : Matrix V W K) (S : Matrix V V K) (p : Packet V W K) :
    Prop where
  inside : p.2.2 = S * cut C 1
  reaches : Aᵀ * p.2.2 = p.1ᵀ * cut C 1 + effects p.2.1

theorem start (C : Finset V) (A : Matrix V W K) :
    Fits C A 1 (A,[],cut C 1) := by constructor <;> simp

theorem Fits.light {p : Packet V W K} {B : Matrix V W K}
    (u : Fits C B L p) (v : Bᵀ = Aᵀ * add h f) :
    Fits C A (add h f * L) (p.1,p.2.1,add h f * p.2.2) := by
  constructor
  · simp only [u.inside,Matrix.mul_assoc]
  · simp only [← Matrix.mul_assoc,← v,u.reaches]

theorem Fits.heavy {p : Packet V W K} (u : Fits C A L p) (h : V) (f : V → K) :
    Fits C A (add h f * L) (p.1,(A h,change f p.2.2)::p.2.1,add h f * p.2.2) := by
  constructor
  · simp only [u.inside,Matrix.mul_assoc]
  · simp only [changed,u.reaches,effects_cons]
    abel


end
end FastLDMI.Shear
