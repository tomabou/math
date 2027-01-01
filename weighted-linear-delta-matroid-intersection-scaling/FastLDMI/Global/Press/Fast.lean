import FastLDMI.Global.Press.Rows

/-! # A cached linear-time evaluator of the physical projection -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Press
open Finder Finder.Heavy Finder.Shadow Pulse Delivery
noncomputable section

variable {V U K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [DecidableEq K]
    {v : Axis V} {e : Axis U} {s : Slots V} {B : Matrix V V K}
    {m : Heavy.Machine V K} {u : Record V K} {q : V → ℤ} {a l : ℤ}
    {η f g : V → K} {k h p i j : V} {r : U} {γ n L : ℕ} {S : Finset ℕ}
    {δ : Bool} {x y : U → K} {w : Heavy.Band V K} {src : (V → K) → ℕ → K}
variable {D : Layout V U} (d : Placed D m) (o : Heavy.Core k p s f h u m src γ)
    (c : Heavy.Issued k s B f h q a u m γ)

include c in
theorem gather_le (x : V → K) (z : Signal V K) (i : V) :
    (gather (patches s q m) x z i).time ≤ 22+γ*24 := by
  simp only [gather,bind_time,Pulse.read,patches]
  by_cases b : i ∈ m.special
  · rw [if_pos b]
    change 4+(3+6) ≤ _
    omega
  rw [if_neg b]
  let u := m.bands.filter fun w => w.contains s q i
  change 4+(3+(2+1+((sparse u z.2 i).time+1+(3+1+3)))) ≤ _
  have t : u.length ≤ γ := c.depth i b
  have := sparse_le u z.2 i
  omega

include c in
theorem column_le (x : V → K) (z : Signal V K) (η : V → K) (r : K) (i : V) :
    (column (patches s q m) x z η r i).time ≤ 34+γ*24 := by
  have := gather_le c x z i
  simp only [column,bind_time,Pulse.read,fmul,fsub]
  omega

include c o in
theorem run_le (v : Axis V) (η x : V → K) :
    (run v k m (patches s q m) η x).time ≤ 60*(γ+1)*(v.len+1) := by
  have j : side s h ≤ v.len+1 := by
    unfold side
    rw [Axis.length_eq]
    exact Nat.add_le_add_right (card_le_univ _) 1
  have a := (o.explicit x).2.trans (Nat.mul_le_mul_left _ j)
  have t := tab_le v (column_le c x (m.up x).val η ((m.up x).val.1 k))
  simp only [run,bind_time,ref_time,ref_val,Pulse.read,Pulse.fst]
  nlinarith only [a,t,Nat.zero_le γ,Nat.zero_le v.len,Nat.zero_le (γ*v.len)]

def fast (v : Axis V) (k : V) (s : Slots V) (q : V → ℤ) (l : ℤ)
    (m : Heavy.Machine V K) (g : V → K) := do
  let P ← compileRows v s q m
  let η ← normalize v k m l g
  ref (run v k m P η)

def Computes (γ : ℕ) (E : Matrix V V K) (r : Op V K) :=
  ∀ x, (r x).Ensures (· = E *ᵥ x) γ

include c o in
theorem fast_ok (v : Axis V) (l : ℤ) (g : V → K) :
    (fast v k s q l m g).Ensures
      (Computes (60*(γ+1)*(v.len+1)) (jump k p m.price l u f g))
      (200*(v.len+1)*(γ+1)*side s h) := by
  unfold fast
  apply Ensures.mono
  · apply Pulse.fixed (compileRows_val ..) (compileRows_le ..)
    apply Pulse.fixed (normalize_val o v l g) (normalize_le o v l g)
    exact ⟨fun x => ⟨run_val o c _ _ _,run_le o c _ _ _⟩,le_refl 1⟩
  have j : 1 ≤ side s h := Nat.succ_pos _
  have f := Nat.mul_le_mul_left v.len
    (show 16+m.special.length*12+m.bands.length*43+4 ≤ 20+55*(γ*side s h) by
      have := o.width;have := o.sources;omega)
  nlinarith only [j,f,Nat.mul_le_mul_left v.len j,Nat.zero_le v.len,
    Nat.zero_le (γ*side s h),Nat.zero_le (v.len*γ*side s h)]

end
end FastLDMI.Global.Press
