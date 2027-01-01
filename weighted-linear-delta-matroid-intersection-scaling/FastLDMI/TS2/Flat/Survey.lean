import FastLDMI.TS2.Flat.Build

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

def survey (d : Axis V) (h : V → V) (B : Matrix V V K) :
    Scaling.Task (V → K) (List (Site V K)) :=
  fun f P m => ∃ u, Coordinates.Pour d h B univ f P u m

theorem survey_single (d : Axis V) (h : V → V) (B : Matrix V V K) :
    (survey d h B).Deterministic := by
  rintro _ _ _ _ _ ⟨_,a⟩ ⟨_,b⟩
  obtain ⟨e,_,r⟩ := a.same b
  exact ⟨e,r⟩

def pour (d : Axis V) (h : V → V) (B : Matrix V V K) (f : V → K) :=
  Pulse.call (survey d h B) (survey_single d h B) f []

theorem pour_ok (d : Axis V) (f : V → K) (c : Clean h B univ) :
    (∃ u, View h B univ f (pour d h B f).val u) ∧
    (pour d h B f).time ≤ 1+44000*(Fintype.card V+1)^2 := by
  obtain ⟨P,u,m,r⟩ := Coordinates.poured d f c
  obtain ⟨v,e⟩ := r.correct c
  obtain ⟨x,y⟩ := Pulse.call_run (p:=survey d h B) (x:=f) (y:=P) (n:=m)
    (survey_single d h B) [] ⟨u,r⟩
  rw [pour,x,y]
  exact ⟨⟨u,visible v c⟩,Nat.add_le_add_left (by simpa using e) _⟩

structure Cards (h : V → V) (B : Matrix V V K) (f : V → K) (R : List (List V)) : Prop where
  count : R.length ≤ Fintype.card V
  legal : ∀ Z ∈ R, Z.Nodup ∧ Packet h univ Z.toFinset
  exact : ∀ r, hit h B univ f r ↔ ∃ Z ∈ R, KernelTest B Z.toFinset f r

def assemble (d : Axis V) (h : V → V) (B : Matrix V V K) (k : ℕ) (f : V → K) := do
  let P ← pour d h B f
  let L ← build d h B k P
  flatten L

theorem assemble_ok (d : Axis V) (f : V → K) (c : Clean h B univ)
    (v : Fintype.card V ≤ 2^k) :
    Cards h B f (assemble d h B k f).val ∧
    (assemble d h B k f).time ≤ (44100+rate k)*(Fintype.card V+1)^2 := by
  obtain ⟨⟨u,p⟩,e⟩ := pour_ok d f c
  obtain ⟨z,b⟩ := build_ok d v p
  have a := z.count
  rw [card_univ] at a b
  simp only [assemble,bind_val,bind_time,flatten_val]
  exact ⟨⟨by omega,z.legal,z.miss⟩,by
    have g := flatten_time (build d h B k (pour d h B f).val).val
    nlinarith⟩

end Flat

end
end FastLDMI.TS2
