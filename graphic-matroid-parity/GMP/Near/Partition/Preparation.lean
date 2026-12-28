import GMP.Near.Partition.LayerCost

/-!
# End-to-end preparation of both levels
-/

namespace GMP.Near.Partition

open GMP.Cluster GMP.Cost GMP.Near.Fixed GMP.Near.Archive GMP.Reduction.ArrayCode

theorem phases_spec {k A B C : ℕ} {f : Bool} {s : Near.Source k}
    {a : Near.Source k → Run Header} {p : Base k → Run (Layer k)}
    {q : First k → Run (Layer k)}
    (initial : (a s).1 = header s ∧ (a s).2 ≤ A*(s.1.1+1))
    (left : let v := p (s,header s)
      Primary f ((s,header s),v.1) ∧ v.2 ≤ B*primaryCost ((s,header s),v.1))
    (right : ∀ z : First k, Primary f z →
      StoredBoth f (z,(q z).1) ∧ (q z).2 ≤ C*secondaryCost (z,(q z).1)) :
    let v := phases a p q s
    StoredBoth f (expand (s,v.1)) ∧ v.2 ≤ (A+B+C+1)*layersCost (expand (s,v.1)) := by
  let x := ((s,header s),(p (s,header s)).1)
  let y := (x,(q x).1)
  obtain ⟨complete,work⟩ := right x left.1
  have big : layersCost y = s.1.1+1+primaryCost x+secondaryCost y+2 := rfl
  have cost₁ := initial.2.trans (Nat.mul_le_mul_left A (show s.1.1+1 ≤ layersCost y by omega))
  have cost₂ := left.2.trans (Nat.mul_le_mul_left B (show primaryCost x ≤ layersCost y by omega))
  have cost₃ := work.trans (Nat.mul_le_mul_left C (show secondaryCost y ≤ layersCost y by omega))
  simp only [phases,stage,Cost.bind,keep,initial.1]
  refine ⟨complete,?_⟩
  change (a s).2+((p (s,header s)).2+(q x).2+1)+1 ≤ (A+B+C+1)*layersCost y
  simp only [Nat.add_mul,one_mul]
  omega

theorem layers_spec (F : Type) [Field F] [DecidableEq F] (f : Bool) (k : ℕ) :
    ∃ C : ℕ, ∀ s : Near.Source k, Near.Ready s →
      let v := layers F f k s
      StoredBoth f (expand (s,v.1)) ∧ v.2 ≤ C*layersCost (expand (s,v.1)) := by
  obtain ⟨A,header⟩ := measure_spec F k
  obtain ⟨B,left⟩ := first_spec F f k
  obtain ⟨C,right⟩ := second_spec F f k
  refine ⟨A+B+C+1,?_⟩
  intro s h
  exact phases_spec (a := measure F k) (p := first F f k) (q := second F f k)
    (header s) (left s h) right

end GMP.Near.Partition
