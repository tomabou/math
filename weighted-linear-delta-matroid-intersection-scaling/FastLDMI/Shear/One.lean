import FastLDMI.Veil.Pairs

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

def bump (h : V) (f : V → K) : Matrix V V K :=
  Matrix.of fun i j => if i = h then f j else 0

def add (h : V) (f : V → K) := 1 + bump h f

theorem left (h : V) (f : V → K) (M : Matrix V V K) (i j : V) :
    (add h f * M) i j = M i j + if i = h then ∑ k, f k * M k j else 0 := by
  rw [add,add_mul,Matrix.one_mul,add_apply,Matrix.mul_apply]
  by_cases e : i = h <;> simp [e,bump]

theorem right (h : V) (f : V → K) (E : Matrix W V K) (i : W) (j : V) :
    (E * add h f) i j = E i j + E i h * f j := by
  rw [add,Matrix.mul_add,Matrix.mul_one,add_apply,Matrix.mul_apply]
  simp [bump]

theorem inverse (v : f h = 0) : (add h f)⁻¹ = add h (-f) := by
  apply Matrix.inv_eq_right_inv
  ext i j
  rw [right,add,add_apply,add_apply]
  by_cases e : i = h
  · subst i; simp [bump,v]
  simp [bump,e]

def dir (b : Bool) (o : Event V K) (i : V) :=
  if i = o.hub then 0 else if b then -o.row i else o.row i

@[simp] theorem dir_zero (b : Bool) (o : Event V K) : dir b o o.hub = 0 := if_pos rfl

def map (b : Bool) (o : Event V K) := add o.hub (dir b o)

theorem map_false (a : o.row o.hub = 1) : map false o = act o := by
  ext i j
  by_cases d : i = o.hub
  · subst i
    by_cases e : j = o.hub
    · subst j; simp [map,add,bump,act,fan,a]
    simp [map,add,bump,act,fan,dir,e,Ne.symm e]
  simp [map,add,bump,act,fan,d]

theorem map_true (a : o.row o.hub = 1) : map true o = (act o)⁻¹ := by
  rw [← map_false a,map,map,inverse (dir_zero ..)]
  congr 1
  ext i
  by_cases g : i = o.hub <;> simp [dir,g]


end
end FastLDMI.Shear
