import FastLDMI.Blocking.Pipe.Tree.Shrink

/-! Consecutive column numbers are posted exactly once, including empty or unused positions. -/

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

variable {X Y : Group N K} {stack list₀ : List (Group N K)}
  {g : Fin N → Fin N} {z₀ z₁ : Physical N K} {p₀ : Fin N → K} {F : TF.Book (Fin N) K n}
  {axis : Axis (Fin N)}

open Group

variable {lo hi p r₀ : ℕ} {D E : List (Zone N K)} {ll rr : List (Group N K)}
  {W : Zone N K} {z₂ : Physical N K}

variable {f f₁ f₂ : Forecast N K} {y y₁ y₂ : Stack N K} {t₀ : Trial N K}
  {quota acc : ℕ} {items : List (Record N K)}

variable {s s' : Sheet N} {e e' : Record N K} {w : ℕ} {r₁ : Authority N K}

def issueIds (N b : ℕ) : ℕ → Result (List (Fin N))
  | 0 => ⟨[],readNode 0+produce 1⟩
  | a+1 =>
    let z := issueIds N b a
    if h : b+a < N then
      ⟨⟨b+a,h⟩::z.value,readNode 1+arith1+test1+callWith 3+z.cost+formNode 2+produce 1⟩
    else ⟨[],readNode 1+arith1+test1+produce 1⟩

theorem issueIds_spec (h : b+a ≤ N) :
    (issueIds N b a).value.length = a ∧ (issueIds N b a).cost ≤ 40*a+10 ∧
      ∀ i, i ∈ (issueIds N b a).value ↔ b ≤ i.val ∧ i.val < b+a := by
  induction a with
  | zero =>
    simp only [issueIds,List.length_nil,List.not_mem_nil,Nat.add_zero]
    exact ⟨trivial,by scalar_charges,fun _ => by simp⟩
  | succ a ih =>
    obtain ⟨d,e,f⟩ := ih (by omega)
    simp only [issueIds,dif_pos (by omega : b+a < N),List.length_cons,d,List.mem_cons,f]
    exact ⟨trivial,by scalar_charges,fun _ => by rw [Fin.ext_iff];simp only;omega⟩

abbrev ids (N b a : ℕ) := issueIds N b (a-b)

theorem mem_ids (m : b ≤ n) (w : n ≤ N) (i : Fin N) :
    i ∈ (ids N b n).value ↔ b ≤ i.val ∧ i.val < n := by
  have h : b+(n-b) ≤ N := by omega
  simpa only [Nat.add_sub_cancel' m] using (issueIds_spec h).2.2 i

end
end FastLDMI.Blocking.Tree
