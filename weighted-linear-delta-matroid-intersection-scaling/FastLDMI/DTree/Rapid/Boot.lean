import FastLDMI.DTree.Rapid.Commit

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open Arms.Dag MM Online Slots
namespace Rapid
variable {R : Type} [Fintype R] [DecidableEq R]
    {p : Online.Layout g T R} {d w : Finset I} {j : I} {l l₁ l₂ : List I}
    {g₀ : Kernels} {ε S T' C D U : ℝ} {m n k : ℕ}
    {c : Slots.Chart g T K R} {r r₁ r₂ : Replies g K}
    {post : Post g K} {fee : Fee g K} {ask : Children g K}
    {Z Z₁ Z₂ : LDMI.Mat (Slots T I R) K}

variable [DecidableEq K] {W : Window (Slots T I R) K} {s : Finset (Slots T I R)}

open Arms.Finish
variable {A : LDMI.Mat (Slots T I R) K} {z : Heads g} {ψ : R → V} {H : ℝ}

/-! # Opening the chart with the dense estimate -/

theorem boot (h : MM.Realizes g₀ ε S T' C D) (sc : Density C D ε p.slots.len U)
    (t : Alt E) (q : Alt B) (m : Models c ∅ (signals r)) (a' : A = Slots.read a E F B c)
    (s : Quiet a (signals r) d) (u : IsUnit (table a (signals r) E F B).det) :
    let z := start p g₀ d A r
    Width p.slots.len z.value.1 ∧ Stage a E F B z.value.1 d ∅ c z.value.2 ∧
      z.value.2.table.patches = [] ∧ z.value.2.table.current = z.value.2.table.base ∧
      (z.cost:ℝ) ≤ startFee U p.slots.len 0 (Fintype.card T + 2*d.card) := by
  let J := mask T R d ∅
  let Z := Index.run g₀ p.slots A J
  have reg : Reg A J := by rw [a']; exact (m.regular s t q).mpr u
  have alt : Alt A := by rw [a']; exact read_alt a t q F _
  obtain ⟨e,time⟩ := sc.pivot h p.slots le_rfl A J
  have z := e.swap (e.regular.mpr reg)
  have y := e.alternating alt (e.regular.mpr reg)
  obtain ⟨b₁,b₂⟩ := width_spec p.slots.len p.slots.len (by nlinarith)
  obtain ⟨r₁,r₂⟩ := Buffer.start_ok p.slots Z.value.2
  obtain ⟨v₁,v₂⟩ := selectAll_spec p.slots d
  have init : start p g₀ d A r =
      ⟨((width p.slots.len p.slots.len).value,⟨Pack.plain Z.value.2,r⟩),
      (selectAll p.slots d).cost+(3+5*p.slots.len)+(width p.slots.len p.slots.len).cost+
        Z.cost+(Buffer.start p.slots Z.value.2).cost+24⟩ := by
    unfold start
    rw [Blocking.Emit.Seq.count_eq]
    dsimp only
    rw [v₁]
    unfold Z J at r₁
    rw [r₁]
    rfl
  rw [init]
  refine ⟨b₁,⟨⟨m,s,u,y,?_⟩,Arms.Finish.initial y _ b₁.pos⟩,rfl,rfl,?_⟩
  · rw [← a']; exact z
  have m₀ : (selectAll p.slots d).cost+(3+5*p.slots.len)+(width p.slots.len p.slots.len).cost+
        (Buffer.start p.slots Z.value.2).cost+24 ≤
        98*(p.slots.len+1)^2 := by
    nlinarith only [v₂,b₂,r₂,Nat.zero_le p.slots.len,Nat.zero_le (p.slots.len^2)]
  let y₀ := (selectAll p.slots d).cost+(3+5*p.slots.len)+(width p.slots.len p.slots.len).cost+
        (Buffer.start p.slots Z.value.2).cost+24
  have w : (y₀:ℝ) ≤ U * ((98*(p.slots.len+1)^2:ℕ):ℝ) :=
    (Nat.cast_le.mpr m₀).trans (le_mul_of_one_le_left (by positivity) sc.large)
  unfold startFee
  rw [Nat.zero_mul,Nat.add_zero]
  unfold y₀ at w
  change (Z.cost:ℝ) ≤ _ at time
  dsimp only
  push_cast at time w ⊢
  linarith only [time,w]

end Rapid

end
end FastLDMI.DTree
