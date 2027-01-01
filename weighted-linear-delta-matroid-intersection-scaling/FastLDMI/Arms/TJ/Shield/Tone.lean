import FastLDMI.Arms.TJ.Shield.Fiber

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Shield

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j : V}
    {k n q c : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}
    {G : TF.Book V K n} {e : Fin n} {Q : V → ℤ} {a : K}
    {u : ℕ → Bool}

variable {I : Type} [Fintype I] [LinearOrder I] {C : Board I K} {Q : I → ℤ}
    {z : ℤ} {x y : Symbol I K} {r t : Term I K} {i j k a b : I}
    {L A J w g h : Finset I} {φ ψ : I → I} {P : Script I K}
    {marks : List (Mark I K)} {tag : I × I} {v : Label I K}
    {T : List (I × I)} {S : List (Script I K)}

structure Coherent (C : Board I K) (Q : I → ℤ) : Prop where
  head : ∀ i j, C.1 i ≠ 0 → C.1 j ≠ 0 → Q i = Q j
  row : ∀ i j k, C.2 i k ≠ 0 → C.2 j k ≠ 0 → Q i = Q j

def Uses (Q : I → ℤ) (z : ℤ) (t : Term I K) :=
  ∀ ρ η, (∀ i, Q i = z → ρ i = η i) → t.val ρ = t.val η

theorem Uses.linear {q : V → ℤ} {v : I → V → K}
    (u : Uses Q z t) (h : ∀ i, Fiber s q (Q i) (v i)) : Fiber s q z (TF.linear v t) := by
  intro i m n
  by_contra e
  have d : TF.row v (Star.unitVec K i) = fun j => v j i := by ext j;simp [TF.row]
  apply n
  rw [←Star.unit_dot i (TF.linear v t),TF.linear_dot,d,u _ 0 (fun j y => ?_),Term.zero]
  exact Classical.byContradiction fun w => e ((h j i m w).trans y)

structure Tone (C : Board I K) (Q : I → ℤ) (z : ℤ) (x : Symbol I K) : Prop where
  term : Uses Q z x.e
  head : x.f ≠ 0 → ∀ i, C.1 i ≠ 0 → Q i = z
  row : ∀ k, x.r k ≠ 0 → ∀ i, C.2 i k ≠ 0 → Q i = z

theorem Coherent.tone (h : Coherent C Q) (j : I) : Tone C Q (Q j) (symbols C j) :=
  ⟨fun _ _ b => b j rfl,fun m i n => h.head i j n m,
    fun k m i n => h.row i j k n m⟩

theorem Tone.mask (e : Tone C Q z x) (w : Finset I) : Tone C Q z (x.mask w) := by
  refine ⟨e.term,e.head,fun k y => e.row k ?_⟩
  exact fun m => y (by simp [Symbol.mask,m])

theorem Tone.diff (e : Tone C Q z x) (h : Coherent C Q) (j k : I) :
    Tone C Q z (x.diff (symbols C j) k) := by
  let a := -(x.r k / C.2 j k)
  have b (d : a ≠ 0) : Q j = z := e.row k
    (fun m => d (by simp [a,m])) j (fun m => d (by simp [a,m]))
  by_cases d : a = 0
  · refine ⟨?_,?_,?_⟩
    · intro ρ η l
      change (1:K) * _ + a * _ = (1:K) * _ + a * _
      simp [d,e.term _ _ l]
    · apply fun y => e.head ?_
      change (1:K) * x.f + a * _ ≠ 0 at y
      simpa [d] using y
    intro t y
    apply e.row t
    change (1:K) * x.r t + a * _ ≠ 0 at y
    simpa [d] using y
  have j' := h.tone j
  rw [b d] at j'
  refine ⟨?_,?_,?_⟩
  · intro ρ η l
    simp only [Symbol.diff,Term.val,e.term _ _ l,j'.term _ _ l]
  · intro f i n
    by_cases p : x.f ≠ 0
    · exact e.head p _ n
    exact j'.head (fun y => f (by simp [Symbol.diff,not_not.mp p,y])) _ n
  intro t y i n
  by_cases p : x.r t ≠ 0
  · exact e.row _ p _ n
  exact j'.row t (fun m => y (by simp [Symbol.diff,not_not.mp p,m])) _ n

end Shield

end
end FastLDMI.Arms.TJ
