import FastLDMI.Small.Code.Jobs

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Small.Code
open Arbor Polar Motion Isle Pulse
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {u : ℤ} {m : V → V}
variable {W : Type} [Fintype W] [DecidableEq W] {B A n r fee : ℕ} {D : Finset V}
variable {S : V → Answer V K} {Z : V → Matrix V V K}
variable {b : Bed V K} {v : Axis V}


variable [DecidableEq K]

def level (v : Axis V) (C : Finset V) (h : V) (m : V → V) (l : ℤ)
    (f : V → K) (x : Store V K) (a : Worker V K) := do
  let J ← roots v C x.m
  let w ← tables v C x.m J
  let S ← jobs v C x J a
  process v C x S w h m l f

theorem level_ok (v : Axis V)
    (s : Scope r B P Q C D h q L (.fork l f x.toBed x.nodes))
    (y : Branch P (inside C) h q L l f x.toBed M)
    (p : ∀ i, inside C i → Real P (region (inside C) x.m (x.m i))
      (x.m i) x.q M (x.nodes (x.m i)))
    (u : ∃ i ∈ C, i ∈ D) (a : Worker V K)
    (k : ∀ i ∈ sons C x.m, (a (part C x.m i) i x.q (x.nodes i)).Ensures
      (Correct r B P Q (part C x.m i) D i x.q M (x.nodes i)) (bill v (part C x.m i) B)) :
    let w := level v C h P.mate l f x a
    Correct r B P Q C D h q L (.fork l f x.toBed x.nodes) w.val ∧
    w.time + 100*(v.len+1) ≤ bill v C B := by
  let J := sons C x.m
  have j (i) (t : i ∈ J) : Correct r B P Q (part C x.m i) D i x.q M (x.nodes i)
      ((jobs v C x J a).val i) := by
    rw [jobs_val v C x J a i t]
    exact (k i t).1
  have d := process_correct v s y p u j
  unfold Pulse.Ensures at d
  have z := roots_le v C x.m
  have t := tables_le v C x.m J
  have w := jobs_le v C x J a (fun i g => (k i g).2)
  have c := allocation v y B
  unfold J at *
  simp only [level,bind_val,bind_time,roots_val,tables_val]
  refine ⟨d.1,?_⟩
  rw [Nat.mul_add _ (sons C x.m).card 1] at c
  have e := d.2
  rw [Nat.mul_assoc 60] at t
  rw [Nat.mul_assoc 40] at w
  rw [Nat.mul_assoc 200,Nat.mul_one] at c
  omega


end
end FastLDMI.Small.Code
