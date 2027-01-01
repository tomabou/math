import FastLDMI.Distance.Walk

/-!
# The actual quadratic program for a common numerical unit

The only input masks are the available terminals and the vertices
selected by the numerical rule. No distance matrix is an input to
the inner loop.
-/
open Matrix Finset LDMI Sum
open scoped Matrix Classical
namespace FastLDMI.Distance.Program
open Arbor Micro Micro.Code
noncomputable section
variable {T W I K : Type} [DecidableEq W] [DecidableEq T] [DecidableEq I] [Field K]
  [Fintype T] [Fintype I] [DecidableEq K]

abbrev Job (T W I K : Type) := Store (Axes T I) K × (T → W) × Finset T × Finset W

def enabled (x : Job T W I K) : Finset (Axes T I) :=
  terms I (x.2.2.1.filter fun i => x.2.1 i ∈ x.2.2.2)

def mark (t : Axis T) (w : Axis W) (a : Axis (Axes T I)) (K : Type)
    [Field K] [DecidableEq K] : Micro.Code K (128*(a.len+1)) (enabled (T := T) (W := W) (I := I) (K := K)) := by
  let A := Job T W I K × Axes T I
  let j := (input K (A × T)).first.first.last
  let i := right K A T
  let bit := (j.last.first.mem t i).conj (j.last.last.mem w (j.first.atIdx t i))
  let b := (right K (Job T W I K) (Axes T I)).cases bit (.atom (.flag false))
  let y := mask a b
  refine (y.cap ?_).asFunction ?_
  · simp only [Atom.time]; omega
  intro x
  ext i; cases i <;> simp [enabled,terms]

def partners (a : Axis (Axes T I)) (K A : Type) [Field K] [DecidableEq K] :
    Micro.Code K (64*(a.len+1)) (fun _ : A => (mate : Axes T I → Axes T I)) := by
  let B := A × Axes T I
  let C := B × (I ⊕ I)
  let j := (right K C I)
  let u := (right K B (I ⊕ I)).cases (j.inr I) (j.inl I)
  let f := (right K A (Axes T I)).cases ((right K B T).inl _) (u.inr T)
  let y := tab a f
  refine (y.cap ?_).asFunction ?_
  · simp only [Atom.time]; omega
  intro x
  funext i; rcases i with _|(_|_) <;> rfl

def two (a : Axis (Axes T I)) (x : Job T W I K) :=
  walk a x.1 (enabled x) 2

def runTwo (t : Axis T) (w : Axis W) (a : Axis (Axes T I)) (K : Type)
    [Field K] [DecidableEq K] :
    Micro.Code K (386000*(a.len+1)^2) (two (K := K) (W := W) a) := by
  let A := Job T W I K
  let J := Arbor.Code.Task (Axes T I) K
  let z := (partners a K A).pair ((input K A).first.pair (mark t w a K))
  let v := input K J
  let result := (Arbor.Code.execute a K).last
  let step := v.first.pair (result.pair v.last.last)
  let y := z.seq (step.seq result)
  exact y.cap (by simp only [Atom.time]; nlinarith)

theorem high_unit (t : Axis T) (w : Axis W) (a : Axis (Axes T I))
    {B : Numeric.Tree T W} {S : Chart T I K} {D : MatrixD (Axes T I) W}
    {x : Store (Axes T I) K} {P : Finset W}
    (p : SetUp B S D x) (legal : B.Legal (duration P 1))
    (safe : ∀ v ∈ P, ∀ g, B.AtGap S v g → 2 ≤ g) :
    ∃! r : Store (Axes T I) K × ℕ,
      (runTwo t w a K).run (x,B.pos,S.live,P) r.1 r.2 ∧
      r.2 ≤ 386000*(Fintype.card (Axes T I)+1)^2 ∧
      SetUp (B.shorten (duration P 1)) (S.priceUp (B.prices (duration P 1)))
        (shift (twice B) (double (duration P 1)) D) r.1 := by
  let j : Job T W I K := (x,B.pos,S.live,P)
  refine ⟨(two a j,(runTwo t w a K).time j),⟨⟨rfl,rfl⟩,?_,
    p.raise a legal (by simpa using safe)⟩,fun _ h => Prod.ext h.1.1 h.1.2⟩
  rw [← a.length_eq]; exact (runTwo t w a K).bounded _

end
end FastLDMI.Distance.Program
