import FastLDMI.HI.Session

/-!
# The deterministic action selected by a scan

The empty alternatives for bank exhaustion and malformed branch lists
make the procedures total. They will be excluded by the invariant.
-/
namespace FastLDMI.HI
open LDMI Finset Sum
open scoped symmDiff

structure Victory (T I : Type) where
  distance : ℕ
  terminals : Finset T
  pairs : Finset I

abbrev Move (T I R K : Type) := Session T I R K ⊕ Victory T I

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    {z : Schedule T I R} {A : Mat (Axes T I) K} {S : Session T I R K}
    {B : Board T I R K} {H P Q : Finset (V T I R)} {c g u v : V T I R}

def readTerminals : V T I R → V T I R → Finset T
  | inl i,inl j => {i,j}
  | _,_ => ∅

def Board.firstStep (B : Board T I R K) (axis : Axis (V T I R))
    (P : Finset (V T I R)) (c : V T I R) : Option (V T I R) :=
  seek (fun i => if i ∈ P ∧ B.parent i = c then some i else none) axis.indices

theorem firstStep_spec [Fintype T] (p : Branch B c u P) (m : P.Nonempty) (axis : Axis (V T I R)) :
    ∃ f ∈ P, B.parent f = c ∧ B.firstStep axis P c = some f := by
  obtain ⟨f,hf,pf⟩ := p.first m
  cases r : B.firstStep axis P c with
  | none =>
    have n := seek_none r _ (axis.contains f)
    simp [hf,pf] at n
  | some y =>
    obtain ⟨x,_,h,_⟩ := seek_some r
    by_cases k : x ∈ P ∧ B.parent x = c
    · have e : x = y := by simpa [k.1,k.2] using h
      subst y
      exact ⟨x,k.1,k.2,rfl⟩
    simp [k] at h

namespace Schedule
variable [Fintype T] [Fintype I] [Fintype R] [Field K] [DecidableEq K]
    (z : Schedule T I R) (S : Session T I R K)

def discover (u : V T I R) (i : I) : Move T I R K :=
  let B := S.board
  match z.take B.used with
  | none => inl S.clock
  | some j =>
    let p := B.orient u i
    let C := B.openDouble S.round i j u p.1 p.2
    let H := insert (bud j) (insert (tip j) {p.1,p.2})
    inl (S.publish C u (bud j) H)

def contract (u v c g : V T I R) (P Q : Finset (V T I R)) : Move T I R K :=
  let B := S.board
  if B.owner c = B.owner g then
    if c = g then
      match z.take B.used, B.firstStep z.axis P c with
      | some j,some f =>
        let C := B.attach S.round u v c f (P ∪ Q) j
        let H := insert (bud j) (insert (tip j) (B.span (P ∪ Q)))
        inl (S.publish C u (bud j) H)
      | _,_ => inl S.clock
    else
      let C := B.coalesce S.round u v c (P ∪ Q)
      let H := B.block (B.owner c) ∪ B.span (P ∪ Q)
      inl (S.publish C u (B.owner c) H)
  else inr ⟨S.round,readTerminals c g,B.mask u ∆ B.mask v⟩

def react : Option (Choice T I R) → Move T I R K
  | none => inl S.clock
  | some (u,inl i) => z.discover S u i
  | some (u,inr v) =>
    let p := S.board.climb (2*z.axis.len+1) u v
    z.contract S u v p.c p.g p.left p.right

def scan : Option (Choice T I R) :=
  let B := S.board
  let D := Directory.build z.axis B.rank B.level B.assigned
  B.test S.round S.cursor z.real D z.axis.len

def step : Move T I R K := z.react S (z.scan S)

end Schedule
end FastLDMI.HI
