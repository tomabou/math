import FastLDMI.Global.Marked.Transition
import FastLDMI.Tier.Flux.Charge
import FastLDMI.Tier.Tiny.Enc

/-! # Recovering a complete chart from the signed price and origin arrays -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Marked
open Numeric Numeric.Dynamic Polar Arbor Scaling
noncomputable section

variable {T I K W : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [Field K]
    {A A' : Mat (Axes T I) K} {α : I → ℤ} {B : Numeric.Tree T W}
    {y y' : Numeric.Face T I K} {F Q : Chart T I K}
    {X Y Z : Store (Axes T I) K} {L J G : Square T I K}
    {D : Distance.MatrixD (Axes T I) W}
    {N M u R τ fee g n : ℕ} {data : Data T I} {q : Cap}
    {t : Finset T} {d : Finset I}

open Pulse Tier.Panel

def sign (b : Axis I) (o : Finset I) (w : I → ℤ) :=
  tab b (Tier.Tiny.signed w o)

theorem sign_val (b : Axis I) (o : Finset I) (w : I → ℤ) :
    (sign b o w).val = LDMI.change o w := by
  funext i
  exact Tier.Tiny.signed_val w o i

theorem sign_le (b : Axis I) (o : Finset I) (w : I → ℤ) :
    (sign b o w).time ≤ 4+b.len*16 :=
  tab_le b (n:=12) (Tier.Tiny.signed_time w o)

abbrev Runtime (T I K : Type) := Numeric.Face T I K × State T I K

def load (b : Axis I) (α : I → ℤ) (x : Band T I K) := do
  let u ← Pulse.fst x
  let p ← Pulse.snd x
  let G ← Pulse.fst p
  let A ← Pulse.snd p
  let m ← ref u.marks
  let f ← ref u.snap
  let c ← ref f.saved
  let o ← ref c.saved
  let t ← ref u.active
  let r ← ref u.price
  let X ← ref f.tree
  let w ← Tier.Flux.weights b α m
  let z ← sign b o w
  let S ← ref (Chart.mk A t z r)
  let y ← ref (Numeric.Face.mk S o m)
  let p ← Pulse.join X G
  Pulse.join y p

theorem load_val (b : Axis I) (s : Numeric.Valid A α B y) (X : Store (Axes T I) K)
    (G : Square T I K) :
    (load b α (raw y X G)).val = (y,X,G) := by
  have h : LDMI.change y.origin (Tier.weight α y.marks) = y.chart.fee :=
    s.signs.symm
  simp only [load,bind_val,ref_val,Pulse.fst,Pulse.snd,Pulse.join,raw,display,ordinary,
    Tier.exposed,Tier.Flux.weights_val,sign_val,h]

theorem load_time (b : Axis I) (α : I → ℤ) (x : Band T I K) :
    (load b α x).time ≤ 52 + b.len*41 := by
  have t := Tier.Flux.weights_time b α x.1.marks
  have p := sign_le b x.1.snap.saved.saved (Tier.Flux.weights b α x.1.marks).val
  simp only [load,bind_val,bind_time,ref_val,ref_time,Pulse.fst,Pulse.snd,Pulse.join]
  omega

end
end FastLDMI.Global.Marked
