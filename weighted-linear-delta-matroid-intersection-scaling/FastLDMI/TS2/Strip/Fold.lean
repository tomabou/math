import FastLDMI.TS2.Strip.Chain

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms
noncomputable section
namespace Strip

open Pulse (ref read put tab cons roll fmul fadd fsub fneg bind_val bind_time ref_val ref_time
  roll_val roll_le tab_val tab_le test test_val test_time)
open Star (unitVec)
variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {s t D E W : Finset V}
    {f g : V → K} {i j : V} {a b c d : K} {n k : ℕ}
variable {U : I → Finset V} {A : Bank I V K} {F : Lookup I V K}
    {L M : Work I V K} {X : Item I V K}


variable {p : Cache V K} {q : I}

def carry (B : Matrix V V K) (F : Lookup I V K) (q : I) (x : Rope V K)
    (X : Item I V K) (p : Cache V K) := do
  let S ← Pulse.fst X
  let f ← ref S.normal
  let i ← ref S.pivot
  let g ← read (fun i => B i) i
  let r ← F q i
  let A ← Pulse.snd X
  let y ← read A q
  p.next f g r x y

theorem carry_eq (B : Matrix V V K) (F : Lookup I V K) (q : I) (x : Rope V K)
    (X : Item I V K) (p : Cache V K) :
    (carry B F q x X p).val = (p.next X.1.normal (B X.1.pivot)
      (F q X.1.pivot).val x (X.2 q)).val := rfl

theorem carry_time (r : Table B A F) (q : I) (X : Item I V K) (p : Cache V K) :
    (carry B F q (A q) X p).time ≤ 248+120*(p.data.length + (X.2 q).length) := by
  have z := p.next_time X.1.normal (B X.1.pivot) (F q X.1.pivot).val (A q) (X.2 q)
  have e := r.fee q X.1.pivot
  simp only [carry,bind_val,bind_time,Pulse.fst,Pulse.snd,ref_time,ref_val,Pulse.read]
  omega

def fold (B : Matrix V V K) (F : Lookup I V K) (q : I) (x : Rope V K) (L : Work I V K) :=
  roll L ref (Cache.base V K).val (carry B F q x)

theorem fold_cons (B : Matrix V V K) (F : Lookup I V K) (q : I) (x : Rope V K)
    (X : Item I V K) (L : Work I V K) :
    (fold B F q x (X::L)).val = (carry B F q x X (fold B F q x L).val).val := rfl

theorem fold_step (B : Matrix V V K) (F : Lookup I V K) (q : I) (x : Rope V K)
    (X : Item I V K) (L : Work I V K) :
    (fold B F q x (X::L)).time = 6 + (fold B F q x L).time + 1 +
      (carry B F q x X (fold B F q x L).val).time := rfl

end Strip

end
end FastLDMI.TS2
