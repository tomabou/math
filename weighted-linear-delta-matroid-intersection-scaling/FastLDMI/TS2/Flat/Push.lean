import FastLDMI.TS2.Flat.Emit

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

def push (d : Axis V) (h : V → V) (B : Matrix V V K) (k : ℕ)
    (X : Site V K) (L : List (Line V K)) := do
  let x ← ref X.pivot
  let r ← read (fun i => B i) x
  let T ← ask L r
  let J ← init d h B k X
  let v ← emit J T
  let e ← Pulse.join J.val v
  Pulse.cons e L

theorem push_ok (d : Axis V) (b : Fintype.card V ≤ 2^k) (z : Deck h B t f (TF.rate k) L)
    (a : Link h B f X t) :
    Deck h B (X.zone ∪ t) f (TF.rate k) (push d h B k X L).val ∧
    (push d h B k X L).time ≤ 40+(TF.prep (DNS.budget k) k+48)*X.zone.card^2+
      (TF.rate k+50)*t.card := by
  obtain ⟨⟨n,F,q,e⟩,w,m⟩ := init_ok d a.clean a.active b
  have t := z.nodup (B X.pivot)
  have p := a.cross.disjoint.mono_right (z.answer (B X.pivot)).within
  obtain ⟨H,j,y⟩ := emit_ok q e w p t
  constructor
  · simp only [push,bind_val,ref_val,Pulse.read,Pulse.join,Pulse.cons,y]
    exact z.prepend a q e j
  have i := emit_time e w (ask L (B X.pivot)).val
  rw [q.dim] at i
  have x := z.fee (B X.pivot)
  simp only [push,bind_time,bind_val,ref_time,ref_val,Pulse.read,Pulse.join,Pulse.cons]
  rw [add_mul (TF.prep _ _)]
  omega

def build (d : Axis V) (h : V → V) (B : Matrix V V K) (k : ℕ)
    (P : List (Site V K)) := roll P ref [] (push d h B k)

theorem build_cons (d : Axis V) (h : V → V) (B : Matrix V V K) (k : ℕ)
    (X : Site V K) (P : List (Site V K)) :
    (build d h B k (X::P)).val =
      (push d h B k X (build d h B k P).val).val ∧
    (build d h B k (X::P)).time = 6 + (build d h B k P).time + 1 +
      (push d h B k X (build d h B k P).val).time := ⟨rfl,rfl⟩

end Flat

end
end FastLDMI.TS2
