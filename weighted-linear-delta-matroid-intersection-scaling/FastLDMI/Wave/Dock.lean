import FastLDMI.Arms.TJ.Cull.Main

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Wave
open Arms Dag TJ TJ.Cull
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {A L J U R Z : Finset I} {φ ψ ξ : I → I} {C : Board I K}
    {ρ η τ : I → K} {i j k p : I}
    {P Q : Script I K} {S : List (Script I K)} {T : List (I × I)}
    {o : Order I} {n : ℕ}


/-- The largest index is reserved for one temporary terminal column.
It is absent from each stored partition. -/
structure Dock (C : Board I K) (A : Finset I) (p k : I) : Prop where
  base : Base (view (symbols C) 0) A univ
  hub : p ∈ A
  gap : k ∉ A
  last : ∀ i, i ≤ k

structure State (I : Type) where
  left : Finset I
  rep : I → I
  free : Finset I

structure On (C : Board I K) (A : Finset I) (k : I) (ρ : I → K)
    (L : Finset I) (φ : I → I) : Prop where
  paint : Paint (view (symbols C) ρ) A L φ
  absent : k ∉ L
  fade : Fade (view (symbols C) ρ) univ L

structure Column (I K : Type) where
  head : K
  row : I → K

def put (C : Board I K) (k : I) (x : Column I K) : Board I K :=
  (Function.update C.1 k x.head, Function.update C.2 k x.row)

def step (k : I) (A : Finset I) (b : Bool) := if b then insert k A else A

def plug (k : I) (φ : I → I) := Function.update φ k k
def next (k : I) (ρ : I → K) (x : K) := Function.update ρ k x

structure New (A : Finset I) (k : I) (x : Column I K) (b : Bool) : Prop where
  last : x.row k = 0
  on : b = true → x.head ≠ 0 ∨ ∃ i ∈ A, x.row i ≠ 0
  off : b = false → x.head = 0 ∧ ∀ i, x.row i = 0

variable {b : Bool} {x : Column I K} {c : K}

omit [Fintype I] in
theorem put_eq (e : i ≠ k) :
    view (symbols (put C k x)) (next k ρ c) i = view (symbols C) ρ i := by
  simp [view,symbols,Symbol.atRow,put,Term.val,next,e]

omit [Fintype I] in
theorem put_self :
    view (symbols (put C k x)) (next k ρ c) k = ⟨x.head,c,x.row⟩ := by
  simp [view,symbols,Symbol.atRow,put,Term.val,next]

omit [Fintype I] in
theorem mem_step : i ∈ step k A b ↔ i ∈ A ∨ i = k ∧ b = true := by
  cases b <;> simp [step,or_comm]

omit [Fintype I] in
theorem sub_step : A ⊆ step k A b := fun _ e => mem_step.mpr (.inl e)

omit [Fintype I] in
theorem plug_eq (e : i ≠ k) : plug k φ i = φ i := by simp [plug,e]

omit [Fintype I] in
@[simp] theorem plug_self : plug k φ k = k := by simp [plug]

theorem Dock.ne (w : Dock C A p k) (e : i ∈ A) : i ≠ k :=
  fun a => w.gap (a ▸ e)

theorem Dock.earlier (w : Dock C A p k) (e : i ∈ A) : i < k :=
  lt_of_le_of_ne (w.last _) (w.ne e)

theorem Dock.zero (w : Dock C A p k) (z : ρ k = 0) : view (symbols C) ρ k = 0 := by
  have y := w.base.special k (mem_univ _) w.gap
  exact Col.ext y.1 z (funext y.2)


end
end FastLDMI.Wave
