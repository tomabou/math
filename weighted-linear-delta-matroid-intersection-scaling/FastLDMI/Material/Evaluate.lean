import FastLDMI.Material.Pack

/-!
# Evaluating an update stream
-/

namespace FastLDMI.Material

open Matrix Finset LDMI Polar Polar.Frontier MM MM.Schur TimeSplit Sweep
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n k p m r H N u M : ℕ} {d : Bank} {ε C : ℝ}
variable {A B : Sq K n} {q : Fin k → Fin n} {S : Scheme K k n} {X Y : Rect K k n}

def evaluate (d : Bank) (H : ℕ) (A : Sq K n) (xs : List (Event K n)) :
    Result (Sq K n) :=
  let c := collectRun xs
  let p := c.value.pack
  let t := p.value.run d H A
  ⟨t.value.1,1+c.cost+1+p.cost+1+t.cost+1⟩

def bill (C ε : ℝ) (n u M : ℕ) (xs : List (Event K n)) :=
  (charge C ε n+400)*n*(n*u + M*exceptions xs)+42*xs.length

private theorem payment {n u x y t c l w p : ℕ} (a : 0 < n) (b : 0 < u)
    (ink : w+p=l) (g : t ≤ 256*n*n) (k : y ≤ (c+110)*n*(n*u+x)+30*w) :
    1+(5+12*l)+1+t+1+y+1 ≤ (c+400)*n*(n*u+x)+42*l := by
  have r : n ≤ n*u+x := (Nat.le_mul_of_pos_right _ b).trans (Nat.le_add_right ..)
  have z : 256*n*n+9 ≤ 290*n*(n*u+x) :=
    (show 256*n*n+9 ≤ 290*n*n by nlinarith).trans (Nat.mul_le_mul_left _ r)
  rw [show c+400 = c+110+290 by omega,Nat.add_mul,Nat.add_mul]
  omega

theorem evaluate_spec (z : Regime d ε C H n u M) (a : Alt A) {xs : List (Event K n)}
    (b : Bounded xs H) (h : taps xs ≤ n) :
    (evaluate d H A xs).value = execute A xs ∧
    (evaluate d H A xs).cost ≤ bill C ε n u M xs := by
  have e := (taps_eq xs).le.trans h
  obtain ⟨q,t⟩ := (collect xs).pack_spec z.positive e
  obtain ⟨f,y⟩ := Tape.run_spec z b.good e A
  unfold evaluate
  rw [collect_eq]
  dsimp only
  rw [q]
  refine ⟨f.last.trans (((collect xs).final a).trans (collect_answer A xs)),?_⟩
  have j := ink_total xs
  rw [exception_eq] at y
  exact payment z.positive z.up j t y

end
end FastLDMI.Material
