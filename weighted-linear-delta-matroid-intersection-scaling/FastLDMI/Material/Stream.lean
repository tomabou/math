import FastLDMI.Material.Partition

/-!
# The materializer for an unbounded instruction list

The first chunk has an unconditional square-table allocation fee.
Every later allocation is paid by the combined update widths.
-/

namespace FastLDMI.Material

open Matrix Finset LDMI Polar Polar.Frontier MM MM.Schur TimeSplit Sweep
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n k p m r H N u M : ℕ} {d : Bank} {ε C : ℝ}
variable {A B : Sq K n} {q : Fin k → Fin n} {S : Scheme K k n} {X Y : Rect K k n}

variable {a : ℕ} {h : m ≤ n} {v : Instruction K m} {xs ys : Program K m}
variable {G : Sq K m}

def scale (m : ℕ) := 4*m

theorem fits (m : ℕ) : m ≤ scale m := by unfold scale; omega

def later (d : Bank) (H : ℕ) (G : Sq K m) : List (Program K m) → Result (Sq K m)
  | [] => ⟨G,1+1⟩
  | x::xs =>
    let t := chunk d H (fits m) G x
    let u := later d H t.value xs
    ⟨u.value,1+1+1+t.cost+1+u.cost⟩

def materialize (d : Bank) (H : ℕ) (G : Sq K m) (xs : Program K m) : Result (Sq K m) :=
  let b := pack xs
  let t := chunk d H (fits m) G b.value.head
  let r := later d H t.value b.value.rest
  ⟨r.value,1+1+1+b.cost+2+t.cost+2+r.cost⟩

def price (C ε : ℝ) (n : ℕ) := (charge C ε n+2048)*n

def running (C ε : ℝ) (n u M : ℕ) (xs : Program K m) :=
  price C ε n * (4*width xs*u+2*M*breadth xs)+520*xs.length

def effort (C ε : ℝ) (n u M : ℕ) (xs : Program K m) :=
  price C ε n * (n*u+4*width xs*u+2*M*breadth xs)+600*xs.length+16

omit [Field K] in
theorem running_append (C ε : ℝ) (n u M : ℕ) (xs ys : Program K m) :
    running C ε n u M (xs++ys) = running C ε n u M xs + running C ε n u M ys := by
  rw [running,width_append,breadth_append,List.length_append,running,running]
  ring

omit [Field K] in
theorem large_payment (pos : 0 < scale m) (g : Large xs) (C ε : ℝ) (u M : ℕ) :
    4+chunkCost C ε (scale m) u M xs ≤ running C ε (scale m) u M xs := by
  have h : 0 < xs.length := by
    by_contra! y
    have e := g.1
    rw [List.length_eq_zero_iff.mp (by omega : xs.length = 0)] at e
    simp [width] at e
    simp [scale,e] at pos
  have w : scale m ≤ 4*width xs := Nat.mul_le_mul_left _ g.1
  have e := Nat.mul_le_mul_left (price C ε (scale m))
    (Nat.add_le_add_right (Nat.mul_le_mul_right u w) (2*M*breadth xs))
  unfold chunkCost running
  unfold price at *
  omega

theorem later_spec (z : Regime d ε C H (scale m) u M) (a : Alt G)
    {qs : List (Program K m)} (g : Legal qs.flatten H) (big : ∀ x ∈ qs, Large x) :
    (later d H G qs).value = applyList G qs.flatten ∧
    (later d H G qs).cost ≤ 2+running C ε (scale m) u M qs.flatten := by
  induction qs generalizing G with
  | nil => exact ⟨rfl,Nat.le_add_right _ _⟩
  | cons x xs ih =>
    rw [List.flatten_cons] at g
    have l := big x List.mem_cons_self
    have y := l.2
    obtain ⟨x₀,x₁⟩ := chunk_spec z (fits m) a g.parts.1
      (by unfold scale; omega) (by unfold scale; omega)
    obtain ⟨u₀,u₁⟩ := ih (result_alt a x) g.parts.2
      (fun q h => big q (List.mem_cons_of_mem _ h))
    have p := large_payment z.positive l C ε u M
    simp only [later,List.flatten_cons,x₀,u₀,running_append]
    refine ⟨?_,by omega⟩
    rw [applyList,applyList,applyList,List.foldl_append]

theorem materialize_spec (z : Regime d ε C H (scale m) u M) (a : Alt G)
    (g : Legal xs H) :
    (materialize d H G xs).value = applyList G xs ∧
    (materialize d H G xs).cost ≤ effort C ε (scale m) u M xs := by
  have t := packed g
  have r : width (pack xs).value.head ≤ 2*m := t.recorded.ge.trans t.small
  have h := g
  rw [← t.chain] at h
  obtain ⟨x₀,x₁⟩ := chunk_spec z (fits m) a h.parts.1 (by unfold scale; omega)
    (by unfold scale; omega)
  obtain ⟨u₀,u₁⟩ := later_spec z (result_alt a (pack xs).value.head) h.parts.2 t.large
  simp only [materialize,x₀,u₀,packing_cost]
  constructor
  · have t' := congrArg (applyList G) t.chain
    rw [applyList,List.foldl_append] at t'
    exact t'
  · have y : running C ε (scale m) u M (pack xs).value.head +
        running C ε (scale m) u M (pack xs).value.rest.flatten =
        running C ε (scale m) u M xs := by rw [← running_append,t.chain]
    have b : chunkCost C ε (scale m) u M (pack xs).value.head ≤
        price C ε (scale m)*(scale m*u)+running C ε (scale m) u M (pack xs).value.head := by
      unfold chunkCost running price
      simp only [Nat.mul_add]
      omega
    unfold effort
    unfold running at y
    rw [Nat.add_right_comm (scale m*u),Nat.mul_add,Nat.mul_add]
    unfold running at b u₁
    simp only [Nat.mul_add] at y b u₁
    omega

end
end FastLDMI.Material
