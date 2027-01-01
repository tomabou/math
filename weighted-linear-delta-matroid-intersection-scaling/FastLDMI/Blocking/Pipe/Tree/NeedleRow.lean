import FastLDMI.Blocking.Pipe.Tree.Needle

/-! A deterministic nested scan locates a nonzero column of the complementary projection. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
  {θ : MM.Kernels} {u v : Fin N} {A B : Sq K N} {S P T R U H : Finset (Fin N)}

namespace Needle
variable {f : Fin k → Fin N} {Y Z : Sq K k} {a₀ b₀ : Fin k → K} {p₀ : Fin N → K}

def row (v : Fin k → K) : List (Fin k) → Result (Option (Fin k))
  | [] => ⟨none,readNode 0+formNode 0⟩
  | i :: is =>
    let r := row v is
    ⟨if v i=0 then r.value else some i,
      readNode 2+callWith 2+r.cost+fetch1+test1+pass1+formNode 1⟩

theorem row_spec (v : Fin k → K) (l : List (Fin k)) :
    ((row v l).value = none → ∀ i ∈ l, v i = 0) ∧
    (∀ i, (row v l).value = some i → v i ≠ 0) ∧
    (row v l).cost ≤ 18*l.length+4 := by
  induction l with
  | nil => simp only [row,List.length_nil];exact ⟨by simp,by simp,by scalar_charges⟩
  | cons i l ih =>
    simp only [row,List.length_cons]
    obtain ⟨a,b,c⟩ := ih
    refine ⟨?_,?_,by scalar_charges⟩
    · by_cases e : v i=0 <;> simp [e]
      exact a
    intro j h
    split at h
    · exact b j h
    next s => exact (Option.some.inj h) ▸ s

def across (Y : Sq K k) (l : List (Fin k)) : List (Fin k) → Result (Option (Fin k))
  | [] => ⟨none,readNode 0+formNode 0⟩
  | j :: js =>
    let q := row (Y j) l
    let r := across Y l js
    ⟨q.value.or r.value,readNode 2+fetch1+callWith 2+q.cost+callWith 3+r.cost+
      readNode 1+produce 1⟩

theorem across_spec (Y : Sq K k) (l m : List (Fin k)) :
    ((across Y m l).value = none → ∀ i ∈ l, ∀ j ∈ m, Y i j = 0) ∧
    (∀ j, (across Y m l).value = some j → ∃ i, Y i j ≠ 0) ∧
    (across Y m l).cost ≤ (18*m.length+27)*l.length+4 := by
  induction l with
  | nil => simp only [across,List.length_nil];exact ⟨by simp,by simp,by scalar_charges⟩
  | cons i l ih =>
    obtain ⟨a,b,c⟩ := ih
    obtain ⟨u,v,g⟩ := row_spec (Y i) m
    simp only [across,List.length_cons,mul_add,mul_one]
    refine ⟨?_,?_,by scalar_charges⟩
    · cases e : (row (Y i) m).value with
      | none => exact fun h j t => (List.mem_cons.mp t).elim (fun p => p ▸ u e) (a h j)
      | some j => simp [Option.or]
    intro j h
    cases e : (row (Y i) m).value with
    | none => rw [e] at h;exact b j h
    | some t =>
      rw [e] at h
      obtain rfl := Option.some.inj h
      exact ⟨_,v _ e⟩

end Needle

end
end FastLDMI.Blocking.Tree
