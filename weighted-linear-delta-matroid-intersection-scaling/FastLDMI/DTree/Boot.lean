import FastLDMI.DTree.Start

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # Cost and correctness of initializing the pending stack -/

open Arms.Dag Arms.Finish MM
namespace Online
open Slots
variable {R : Type} [Fintype R] [DecidableEq R] {d w : Finset I} {j : I}
    {b s m n : ℕ} {g₀ : Kernels} {ε S T' C D : ℝ} {l : List I}
    {c : Slots.Chart g T K R}

variable {p : Layout g T R} {x y : State g T K R}

variable {M : ℕ} {U : ℝ} {r : Replies g K} {A : LDMI.Mat (Slots T I R) K}
    [DecidableEq K]

def startFee (U : ℝ) (n M k : ℕ) :=
  U * ((100*(n+1)*(n+1+M*k):ℕ):ℝ)

theorem boot (h : MM.Realizes g₀ ε S T' C D) (sc : Scale C D ε p.slots.len M U)
    (t : Alt E) (q : Alt B) (m : Models c ∅ (signals r)) (a' : A = Slots.read a E F B c)
    (s : Quiet a (signals r) d) (u : IsUnit (table a (signals r) E F B).det) :
    let z := start p g₀ d A r
    Width p.slots.len z.value.1 ∧ Stage a E F B z.value.1 d ∅ c z.value.2 ∧
      z.value.2.table.patches = [] ∧
      (z.cost:ℝ) ≤ startFee U p.slots.len M (Fintype.card T + 2*d.card) := by
  let J := mask T R d ∅
  let Z := Index.run g₀ p.slots A J
  have reg : Reg A J := by rw [a']; exact (m.regular s t q).mpr u
  have alt : Alt A := by rw [a']; exact read_alt a t q F _
  obtain ⟨e,k⟩ := Index.run_spec h p.slots A J
  have z := e.swap (e.regular.mpr reg)
  have y := e.alternating alt (e.regular.mpr reg)
  obtain ⟨b₁,b₂⟩ := width_spec p.slots.len p.slots.len (by nlinarith)
  obtain ⟨r₁,r₂⟩ := Buffer.start_ok p.slots Z.value.2
  obtain ⟨v₁,v₂⟩ := selectAll_spec p.slots d
  have time : (Z.cost:ℝ) ≤ U * (((p.slots.len+1)*(p.slots.len+1+M*J.card):ℕ):ℝ) :=
    k.trans ((mul_le_mul_of_nonneg_left (min_le_left _ _) (Blocking.AxisPivot.rate_pos h).le).trans
      (sc.pivot _))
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
  refine ⟨b₁,⟨⟨m,s,u,y,?_⟩,initial y _ b₁.pos⟩,rfl,?_⟩
  · rw [← a']; exact z
  have m₀ : (selectAll p.slots d).cost+(3+5*p.slots.len)+(width p.slots.len p.slots.len).cost+
        (Buffer.start p.slots Z.value.2).cost+24 ≤
        99*((p.slots.len+1)*(p.slots.len+1+M*J.card)) := by
    nlinarith [Nat.zero_le (p.slots.len*M*J.card),Nat.zero_le (M*J.card)]
  let y₀ := (selectAll p.slots d).cost+(3+5*p.slots.len)+(width p.slots.len p.slots.len).cost+
        (Buffer.start p.slots Z.value.2).cost+24
  have w : (y₀:ℝ) ≤ U * ((99*((p.slots.len+1)*(p.slots.len+1+M*J.card)):ℕ):ℝ) :=
    (Nat.cast_le.mpr m₀).trans (le_mul_of_one_le_left (by positivity) sc.large)
  unfold startFee
  rw [← mask_size T R d ∅]
  dsimp only
  unfold y₀ at w
  unfold J at time w
  push_cast at time w ⊢
  linarith only [time,w]

end Online

end
end FastLDMI.DTree
