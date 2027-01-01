import FastLDMI.TS2.Flat.Push

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms
noncomputable section
namespace Flat

open TF Dag
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time roll_val roll_le tab_val tab_le
  test test_val test_time)
open Star (unitVec)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {s t u v w : Finset V}
    {d : Axis V} {f g r : V → K} {i j : V} {a b c : K} {n k l m o : ℕ}
    {X Y : Site V K} {P Q : List (Site V K)} {E : Engine V K} {F : Book V K n}

variable [DecidableEq K] {H : Fin n → List V} {Z y : List V} {R : List (List V)}

variable {L : List (Line V K)} {x : Line V K} {T : List V}

variable {J : Api V K}

def rate (k : ℕ) := TF.prep (DNS.budget k) k + TF.rate k + 150

theorem expense {x y p r : ℕ} (b : 0 < x)
    (c : o ≤ (p+r+150)*y^2 + 3) (q : m ≤ 40+(p+48)*x^2+(r+50)*y) :
    6+o+1+m ≤ (p+r+150)*(x+y)^2+3 := by
  have t : (r+50)*y ≤ (p+r+150)*(x*y) :=
    Nat.mul_le_mul (by omega) (Nat.le_mul_of_pos_left _ b)
  have e : 47 ≤ 102*x^2 := by nlinarith
  nlinarith only [c,q,e,t,Nat.zero_le (r*x^2),Nat.zero_le ((p+r+150)*(x*y))]

theorem build_ok (d : Axis V) (b : Fintype.card V ≤ 2^k) (z : View h B s f P u) :
    Deck h B s f (TF.rate k) (build d h B k P).val ∧
    (build d h B k P).time ≤ rate k*s.card^2 + 3 := by
  induction P generalizing s with
  | nil => exact ⟨Deck.empty z _,Nat.le_add_left _ _⟩
  | cons X P ih =>
    obtain ⟨t,rfl,a,v⟩ := z.step
    obtain ⟨i,j⟩ := ih v
    obtain ⟨x,y⟩ := push_ok d b i a
    rw [(build_cons d h B k X P).1,(build_cons d h B k X P).2,
      card_union_of_disjoint a.cross.disjoint]
    exact ⟨x,expense (card_pos.mpr ⟨_,a.active.mem⟩) j y⟩

def flatten (L : List (Line V K)) := roll L Pulse.snd [] append

theorem flatten_val (L : List (Line V K)) : (flatten L).val = cards L := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    change (append x.2 (flatten L).val).val = _
    rw [append_val,ih];rfl

theorem flatten_time (L : List (Line V K)) :
    (flatten L).time ≤ 3+12*((cards L).length+L.length) := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons x L ih =>
    change 7+(flatten L).time+1 + (append x.2 (flatten L).val).time ≤ _
    have u := append_time x.2 (flatten L).val
    rw [show cards (x::L) = x.2 ++ cards L by rfl,List.length_append,List.length_cons]
    omega

end Flat

end
end FastLDMI.TS2
