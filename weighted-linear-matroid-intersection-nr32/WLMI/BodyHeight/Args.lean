import WLMI.BodyHeight.Signed

/-! # Assembling a value from scalar leaves with known origins -/
noncomputable section
namespace WLMI.BodyHeight
open History Twin WeightBits

variable {S T : V → Prop} {x y : V} {k : ℕ}

inductive Args (S : V → Prop) : V → Prop
  | unit : Args S .unit
  | nat {n : ℕ} (h : S (.nat n)) : Args S (.nat n)
  | int {n : ℤ} (h : S (.int n)) : Args S (.int n)
  | real {r : ℝ} (h : S (.real r)) : Args S (.real r)
  | bit {p : Bool} : Args S (.bit p)
  | field {a : ℚ} : Args S (.field a)
  | prod {x y : V} (hx : Args S x) (hy : Args S y) : Args S (.prod x y)
  | empty : Args S .empty
  | full {x : V} (hx : Args S x) : Args S (.full x)
  | left {x : V} (hx : Args S x) : Args S (.left x)
  | right {x : V} (hx : Args S x) : Args S (.right x)
  | stack {xs : List (V)} (h : ∀ x ∈ xs, Args S x) : Args S (.stack xs)
  | array {n : ℕ} {f : Fin n → V} (h : ∀ i, Args S (f i)) :
      Args S (.array f)

theorem Args.fst (h : Args S x) : Args S x.fst := by
  cases h <;> simp only [Value.fst] <;> first | exact .unit | assumption

theorem Args.snd (h : Args S x) : Args S x.snd := by
  cases h <;> simp only [Value.snd] <;> first | exact .unit | assumption

theorem Args.items (h : Args S x) : ∀ v ∈ x.items, Args S v := by
  cases h <;> simp_all [Value.items]

theorem Args.read (h : Args S x) (i : ℕ) : Args S (x.read i) := by
  cases h <;> simp only [Value.read] <;> try exact .unit
  split
  · apply_assumption
  · exact .unit

theorem Args.pop {s : List (V)} (h : ∀ v ∈ s, Args S v) :
    Args S (Value.pop s) := by
  cases s with
  | nil => exact .empty
  | cons x xs =>
    exact .full (.prod (h x (List.mem_cons_self ..)) (.stack
      (fun y hy => h y (List.mem_cons_of_mem _ hy))))

theorem Args.maybe (h : Args S x) (he : x.maybe = some y) : Args S y := by
  cases h <;> simp_all [Value.maybe]

theorem Args.out_left (h : Args S x) (he : x.out = .inl y) : Args S y := by
  cases h <;> simp_all [Value.out] <;> subst y <;> exact .unit

theorem Args.out_right (h : Args S x) (he : x.out = .inr y) : Args S y := by
  cases h <;> simp_all [Value.out]

theorem Args.natural (h : Args S x) (z : S (.nat 0)) : S (.nat x.natural) := by
  cases h <;> simp only [Value.natural] <;> assumption

theorem Args.weight (h : Args S x) (z : S (.real 0)) : S (.real x.weight) := by
  cases h <;> simp only [Value.weight] <;> assumption

theorem Args.mono (h : Args S x) (f : ∀ v, S v → T v) : Args T x := by
  induction h with
  | unit => exact .unit
  | nat hx => exact .nat (f _ hx)
  | int hx => exact .int (f _ hx)
  | real hx => exact .real (f _ hx)
  | bit => exact .bit
  | field => exact .field
  | prod _ _ ih ik => exact .prod ih ik
  | empty => exact .empty
  | full _ ih => exact .full ih
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | stack _ ih => exact .stack ih
  | array _ ih => exact .array ih

theorem args_good {s : WeightBits.State k}
    (hs : ∀ v, S v → (policy k).Good s v) (h : Args S x) : (policy k).Good s x := by
  change Covered s.den s.bound x
  induction h with
  | unit => exact .unit
  | nat hx | int hx | real hx => exact hs _ hx
  | bit => exact .bit
  | field => exact .field
  | prod _ _ ih ik => exact .prod ih ik
  | empty => exact .empty
  | full _ ih => exact .full ih
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | stack _ ih => exact .stack ih
  | array _ ih => exact .array ih

end WLMI.BodyHeight
