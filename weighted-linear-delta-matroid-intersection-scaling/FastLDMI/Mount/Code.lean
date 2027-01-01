import FastLDMI.Mount.Initial

/-! # Initializing the arrays and leaf records -/
open Matrix Sum Finset LDMI
open scoped Matrix Classical
namespace FastLDMI.Mount.Program
open Numeric Entry Distance Arbor Polar Micro Micro.Code
noncomputable section
variable {T W I K : Type} [DecidableEq T] [DecidableEq I] [Field K] [DecidableEq K]
  [Fintype T] [Fintype I]

def center (K : Type) [Field K] [DecidableEq K] (T I : Type) :
    Micro.Code K 64 (head : Axes T I → Axes T I) := by
  let A := Axes T I
  let B := A × (I ⊕ I)
  let j := (right K B I).inl I
  let q := ((right K A (I ⊕ I)).cases j j).inr T
  let y := (input K A).cases ((right K A T).inl _) q
  refine (y.cap ?_).asFunction ?_
  · simp only [Atom.time]; omega
  rintro (i|i|i) <;> rfl

def neg (K : Type) [Field K] [DecidableEq K] {V : Type} (a : Axis V) :
    Micro.Code K (64*(a.len+1)^2) (fun A : Matrix V V K => -A) := by
  let v := input K ((Matrix V V K × V) × V)
  let b := v.first.first.entry a a v.first.last v.last
  exact ((tab a (tab a (b.use .neg))).use .matrix).cap (by simp only [Atom.time]; nlinarith)

def ident (K : Type) [Field K] [DecidableEq K] {V : Type} [DecidableEq V]
    (a : Axis V) (A : Type) :
    Micro.Code K (64*(a.len+1)^2) (fun _ : A => (1 : Matrix V V K)) := by
  let v := input K ((A × V) × V)
  let b := (v.first.last.index a v.last).branch (one K _) (zero K _)
  let y := (tab a (tab a b)).use .matrix
  refine (y.cap ?_).asFunction ?_
  · simp only [Atom.time]; nlinarith
  intro x; ext i j
  simp [one_apply]

def leaves (K : Type) [Field K] [DecidableEq K] (a : Axis (Axes T I)) :
    Micro.Code K (192*(a.len+1)^2) (twigs (T := T) (I := I) (K := K)) := by
  let V := Axes T I
  let A := Matrix V V K
  let y := ((ident K a A).pair (neg K a)).use .leaf
  let b := right K (Twig V K) V
  let z := (b.cases (.atom .point) ((left K _ _).first))
  let r := y.seq (tab a z)
  refine (r.cap ?_).asFunction ?_
  · simp only [Atom.time]; nlinarith
  intro x; funext i; cases i <;> rfl

def border (K : Type) [Field K] [DecidableEq K] (a : Axis (Axes T I)) :
    Micro.Code K (256*(a.len+1)^2) (contact (T := T) (I := I) (K := K)) := by
  let V := Axes T I
  let u := input K ((Matrix V V K × V) × V)
  let i := u.first.last
  let j := u.last
  let h := center K T I
  let e := (i.seq h).index a (j.seq h)
  let b := (u.first.first.entry a a i j).use .neg
  let r := (tab a (tab a (e.branch (zero K _) b))).use .matrix
  refine (r.cap ?_).asFunction ?_
  · simp only [Atom.time]; nlinarith
  intro x; ext i j; simp [contact]

abbrev Input (V K : Type) := Matrix V V K × (V → ℤ)

def build (K : Type) [Field K] [DecidableEq K] (a : Axis (Axes T I)) :
    Micro.Code K (768*(a.len+1)^2)
      (fun z : Input (Axes T I) K => materialize z.1 z.2) := by
  let V := Axes T I
  let A := Input V K
  let h := tab a ((right K A V).seq (center K T I))
  let p := (left K A V).last.atIdx a (right K A V)
  let q := tab a ((small K _ 2 (by decide)).times p)
  let b := (left K (Matrix V V K) (V → ℤ)).seq (border K a)
  let t := (left K (Matrix V V K) (V → ℤ)).seq (leaves K a)
  let y := (((h.pair (q.pair b)).use .makeBed).pair t).use .makeStore
  exact y.cap (by simp only [Atom.time]; nlinarith)

theorem mount (a : Axis (Axes T I)) [DecidableEq W] {S : Initial T W I K}
    {F : Finset I → Prop} {c : I → ℤ} {g : ℤ}
    (z : S.Cert F c g) (l : ℤ) :
    ∃! r : Store (Axes T I) K × ℕ, (build K a).run (Matrix.of S.mat,S.prices) r.1 r.2 ∧
      r.2 ≤ 768*(Fintype.card (Axes T I)+1)^2 ∧
      SetUp S.tree (S.face l c).chart (distances S) r.1 := by
  refine ⟨(start S,(build K a).time (Matrix.of S.mat,S.prices)),⟨⟨rfl,rfl⟩,?_,
    Cert.setUp z l⟩,fun _ h => Prod.ext h.1.1 h.1.2⟩
  rw [← a.length_eq]; exact (build K a).bounded _

end
end FastLDMI.Mount.Program
