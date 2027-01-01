import FastLDMI.Shade.Scope

open Matrix Finset Sum
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Shade
open Arbor Polar Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {D J : Finset V} {R S : Rep V K} {T : Table V K} {r s : U} {A : Matrix V V K}
open Small Isle
variable {τ : Twig V K} {t n B : ℕ} {d : Motion.Decision V K}
open Stability
open Motion
variable {F : V → Answer V K} {Z : V → Matrix V V K} {z : Answer V K}
open Unroll
variable {s v w : List (Stamp V K)} {c : Stamp V K} {r r' : List (Event V K)}
  {X Y Z₁ : Stripe V K} {o : Event V K} {φ : Finset V → Bool}

def mask (D : Finset V) (r : List (Event V K)) (c : ℕ) := guard D r (3*(c*D.card))

theorem quiet_cost [DecidableEq K] {c : ℕ} (w : Given n c P Q C D h x L)
    (s : Solved n P Q C h x.q L (x.nodes h) z M)
    (b : History n (c*D.card) P Q D C h x.q L (x.nodes h) z M)
    (u : Run P C x L r) (v : Run Q C z.out M r') :
    cover D (mask D r c) r + cover D (mask D r c) r' ≤ 9*c*C.card*D.card := by
  rw [cover_eq u,cover_eq v,← sum_add_distrib]
  refine le_trans (sum_le_sum (g:=fun _ => 9*(c*D.card)) ?_) ?_
  · intro i g
    have e := Shade.agreement w s b u v g
    obtain ⟨_,_,_,u⟩ := u
    obtain ⟨_,_,_,v⟩ := v
    rw [← remain_dues u,← remain_dues v,mask]
    have := e.old
    have := e.new
    change _ ≤ 9*(c*D.card)
    omega
  simp only [sum_const,smul_eq_mul]
  exact le_of_eq (by ring)

theorem affected (d : ¬quiet D C) (c : ℕ) (r : List (Event V K)) :
    mask D r c C = false := Bool.eq_false_iff.mpr (fun y => d ((closed ..).empty y))

theorem compatible [DecidableEq K] {c : ℕ} (w : Given n c P Q C D h x L)
    (s : Solved n P Q C h x.q L (x.nodes h) z M)
    (b : History n (c*D.card) P Q D C h x.q L (x.nodes h) z M)
    (u : Run P C x L r) (v : Run Q C z.out M r') (i : V) :
    selected (mask D r c) (spine D i (stripe (expand C x))) =
      selected (mask D r c) (spine D i (stripe (expand C z.out))) := by
  by_cases k : i ∈ C
  · exact (Shade.agreement w s b u v k).same
  simp only [spine,stripe,expand,pad,if_neg k,visit]


end
end FastLDMI.Shade
