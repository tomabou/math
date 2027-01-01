import FastLDMI.Material.Expand

/-!
# Workload and overlap after serialization
-/

namespace FastLDMI.Material

open Matrix Finset LDMI Polar Polar.Frontier MM MM.Schur TimeSplit Sweep
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n k p m r H N u M : ℕ} {d : Bank} {ε C : ℝ}
variable {A B : Sq K n} {q : Fin k → Fin n} {S : Scheme K k n} {X Y : Rect K k n}

variable {a : ℕ} {h : m ≤ n} {v : Instruction K m} {xs ys : Program K m}

structure Shape (h : m ≤ n) (xs : Program K m) (w : List (Event K n)) : Prop where
  length : w.length ≤ xs.length+2*width xs
  reads : taps w ≤ 2*width xs
  extra : exceptions w = 2*breadth xs
  gates : ∀ g ∈ events w, g.Valid
  overlap : ∀ i : Fin n,
    touches w i = if e : i.val < m then frequency xs ⟨i.val,e⟩ else 0

theorem expand_shape (h : m ≤ n) (g : v.Regular) (e : a+v.width ≤ n) :
    Shape h [v] (expand h a v) := by
  cases v with
  | add x =>
    constructor <;> simp [expand,taps,events,exceptions,touches,mass,width,breadth,
      frequency,Instruction.range,Instruction.broad,Instruction.width,flagged]
  | ordinary i r z =>
    constructor
    · simp [expand,width,Instruction.width]
    · simp [expand,taps,events,width,Instruction.width]
    · simp [expand,events,exceptions,mass,ordinary,flagged,breadth,Instruction.broad]
    · intro u m
      have t : u = ordinary h i r z := by simpa [events,expand] using m
      subst u
      exact ordinary_valid h g
    · intro j
      by_cases w : j.val < m <;>
        simp [expand,touches,mass,events,ordinary,frequency,Instruction.range,embedZone,w,flagged]
  | many k q R =>
    change a+k ≤ n at e
    rw [expand,dif_pos e]
    obtain ⟨x,y,z,t,u⟩ := pair_shape (firstAxes h) (reserve a e) q R
    refine ⟨?_,?_,?_,t,fun i => ?_⟩
    · simp [x,width,Instruction.width]
    · simp [y,width,Instruction.width]
    · simp [z,breadth,Instruction.broad]
    · simp [Nat.eq_zero_of_le_zero (u i),frequency,Instruction.range,flagged]

theorem Shape.append {l r : List (Event K n)} (x : Shape h xs l) (y : Shape h ys r) :
    Shape h (xs++ys) (l++r) := by
  have w : width (xs++ys) = width xs+width ys := by simp [width]
  have b : breadth (xs++ys) = breadth xs+breadth ys := by simp [breadth]
  constructor
  · rw [List.length_append,List.length_append,w]
    have := x.length
    have := y.length
    omega
  · rw [taps_append,w]
    have := x.reads
    have := y.reads
    omega
  · rw [except_append,x.extra,y.extra,b,Nat.mul_add]
  · intro g a
    rw [events_append,List.mem_append] at a
    exact a.elim (x.gates _) (y.gates _)
  · intro i
    rw [touch_append,x.overlap,y.overlap]
    split <;> simp [frequency]

theorem compile_shape (h : m ≤ n) (g : Legal xs H) (e : a+width xs ≤ n) :
    Shape h xs (compile h a xs) := by
  induction xs generalizing a with
  | nil =>
    constructor <;> simp [compile,taps,events,exceptions,touches,mass,width,breadth,frequency]
  | cons v xs ih =>
    change a+(v.width+width xs) ≤ n at e
    have t : Legal xs H := by
      refine ⟨fun u y => g.1 _ (List.mem_cons_of_mem _ y),fun i => ?_⟩
      exact (Nat.le_add_left (frequency xs i) (flagged (v.range i))).trans (g.2 i)
    exact (expand_shape h (g.1 v List.mem_cons_self) (a:=a) (by omega)).append
      (ih (a:=a+v.width) t (by omega))

theorem Shape.bounded {w : List (Event K n)} (x : Shape h xs w) (g : Legal xs H) :
    Bounded w H := by
  refine ⟨x.gates,fun i => ?_⟩
  rw [x.overlap]
  split
  · exact g.2 _
  · exact Nat.zero_le _

end
end FastLDMI.Material
