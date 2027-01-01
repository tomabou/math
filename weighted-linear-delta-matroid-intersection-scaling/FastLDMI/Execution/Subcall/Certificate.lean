import FastLDMI.Execution.Subcall.Realize

/-! # Exact billing with no remaining service prices -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Subcalls
open Scaling Global Numeric Numeric.Machine Numeric.Dynamic
noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

variable [Field K] [DecidableEq K] {p : Bank m i K} {b : Book p}
  {e : Boundary.Op m i K} {t : Boundary.Stream m i K} {l : List Token}
  {w : List CallTree.Piece}

open CallTree

/-- A contiguous interval, unique output and unique instructions at
the same argument, for one concrete table entry of this very job. -/
def Account (b : Book p) (l : List Token) (j : Job) : Prop :=
  ∃ (s : Translation j.op) (r : Tape) (a z : List Token),
    b.Listed s ∧ l = a ++ r.map token ++ z ∧ elapsed r = j.ticks ∧
    ∀ v k, s.code.run j.arg v k ↔ v = j.effect.result ∧ k = r

structure Bill (b : Book p) (w : List Piece) (l : List Token) : Prop where
  time : duration w = clock l
  formula : duration w = (directSteps l).length + sumTimes l
  partition : l.length = (directSteps l).length + (expressions l).length
  publicSteps : l.filterMap Token.external = CallTree.units w
  inside : ∀ j ∈ jobs w, Account b l j

theorem Realize.bill (h : Realize b w l) : Bill b w l := by
  refine ⟨h.same_time.symm,h.same_time.symm.trans (split l).2,(split l).1,
    h.same_inputs,?_⟩
  intro j u
  obtain ⟨a,r,z,k,v⟩ := h.interval u
  obtain ⟨s,m,e⟩ := k.entry
  exact ⟨s,r,a,z,m,v,k.time,e⟩

/-- The existence of an installed listing is part of this assertion.
The properties hold for every legal listing, in particular the concrete
one computed at compilation. -/
structure Certified (p : Bank m i K) (w : List Piece) : Prop where
  present : Nonempty (Book p)
  available : ∀ b : Book p, ∃ l, Realize b w l
  billed : ∀ (b : Book p) (l : List Token), Realize b w l → Bill b w l

theorem certify (b : Book p) (a : Boundary.Certified p w) : Certified p w :=
  ⟨⟨b⟩,fun c => generate c a,fun _ _ u => u.bill⟩

end
end FastLDMI.Subcalls
