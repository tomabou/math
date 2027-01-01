import FastLDMI.Small.Code.Complete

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

def process (v : Axis V) (C : Finset V) (x : Store V K) (S : V → Answer V K)
    (w : V → List V) (h : V) (m : V → V) (l : ℤ) (f : V → K) := do
  let z ← entrance v C x S w
  let g ← prepare v C x.m S f
  let p ← read x.q h
  let y ← Leap.Code.run v C h m l z p g
  reflect v C x.m S h g z y

theorem process_val (v : Axis V) (z : Surface P (inside C) x.toBed M) (S : V → Answer V K)
    (a : h ∈ C) (m : V → V) (l : ℤ) (f : V → K) :
    (process v C x S (bank v C x.m) h m l f).val =
    complete C x S h f (jump v C x S h m l f).val := by
  simp only [process,bind_val,entrance_val v z,prepare_val,Pulse.read,reflect_val _ _ _ _ _ _ _ a]
  rfl

theorem process_le (v : Axis V) (z : Surface P (inside C) x.toBed M)
    (S : V → Answer V K) (h : V) (m : V → V) (l : ℤ) (f : V → K)
    (w : (jump v C x S h m l f).val.log.length ≤ 2*(B+1))
    (b : (jump v C x S h m l f).time ≤
      19+260000*extent v C*(jump v C x S h m l f).val.log.length) :
    (process v C x S (bank v C x.m) h m l f).time ≤
      524000*extent v C*(B+1) + 60*crosses C x.m := by
  have a := entrance_le v C x S
  have c := prepare_le v C x.m S f
  have d := reflect_le v C x.m S h (trial C x.m S f) (start C x S) (jump v C x S h m l f).val
  have u : 1 ≤ extent v C := by unfold extent; omega
  have j := Nat.mul_le_mul_left (extent v C) w
  have g := Nat.mul_le_mul_left (extent v C) (Nat.le_add_left 1 B)
  simp only [process,bind_time,bind_val,entrance_val v z,prepare_val,Pulse.read]
  unfold jump at *
  nlinarith

theorem process_correct (v : Axis V)
    (s : Scope r B P Q C D h q L (.fork l f x.toBed x.nodes))
    (y : Branch P (inside C) h q L l f x.toBed M)
    (p : ∀ i, inside C i → Real P (region (inside C) x.m (x.m i))
      (x.m i) x.q M (x.nodes (x.m i)))
    (u : ∃ i ∈ C, i ∈ D)
    (b : ∀ i ∈ sons C x.m, Correct r B P Q (part C x.m i) D i x.q M (x.nodes i) (S i)) :
    (process v C x S (bank v C x.m) h P.mate l f).Ensures
      (Correct r B P Q C D h q L (.fork l f x.toBed x.nodes))
      (524000*extent v C*(B+1) + 60*crosses C x.m) := by
  obtain ⟨g,c,d⟩ := finish v s y p u b
  rw [← s.raise.same]
  exact ⟨by rw [process_val v y.low S s.root]; exact g,process_le v y.low S h _ l f c d⟩


end
end FastLDMI.Small.Code
