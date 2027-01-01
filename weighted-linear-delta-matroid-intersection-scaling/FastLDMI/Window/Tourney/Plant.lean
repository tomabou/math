import FastLDMI.Window.Tourney.Stream

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Tourney
open MM (Result)
open Arms.Dag (steps)
variable {V : Type} [DecidableEq V]
  {A B C : Finset (V × V)} {q : V → ℤ} {i j k : V}
  {s t : List V} {r h : V × V} {a b n d : ℕ}
  {u l : ℤ} {z : Option (V × V)} {g : V → V → Result ℤ}
variable {x y : Heap V}

variable {test : V × V → Result Bool}

variable [Fintype V] {p p' : V → Result Bool} {F G : Finset V} {v : Axis V}


def grid (q : V → ℤ) (F G : Finset V) :=
  (F ×ˢ G).filter fun r => 0 ≤ q r.1 + q r.2

theorem inGrid : r ∈ grid q F G ↔ r.1 ∈ F ∧ r.2 ∈ G ∧ 0 ≤ q r.1 + q r.2 := by
  simp [grid,and_assoc]

def plant (v : Axis V) (p p' : V → Result Bool) (q : V → ℤ) (g : V → V → Result ℤ) :=
  let s := stream v p q
  let z := Spool.fill v fun i => ⟨-q i,steps [.read,.read,.read,.read,.mul,.write]⟩
  let t := stream v p' z.value
  let r := prepare q g s.value t.value
  (⟨r.value,s.cost+z.cost+t.cost+r.cost+steps [
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.write]⟩ : Result (Heap V))

theorem plant_ok (v : Axis V) (u₁ : Chooses p F) (v₁ : Chooses p' G)
    (e : Cheap g) (w : ∀ j ∈ G, ∀ i k, q i ≤ q k → (g i j).value ≤ (g k j).value) :
    let h := plant v p p' q g
    Fit g (v.len.log2+1) (grid q F G) h.value ∧ h.cost ≤
      800*(v.len.log2+1)*(v.len+1) := by
  obtain ⟨a₁,a₂,a₃,a₄,a₅⟩ := stream_ok v u₁ q
  obtain ⟨b₁,b₂,b₃,b₄,b₅⟩ := stream_ok v v₁ (-q)
  have k : ∀ j ∈ (stream v p' (-q)).value, Ordered g j (stream v p q).value := by
    intro j u
    exact List.Pairwise.imp (fun {i h} z => w j ((b₁ j).mp u) i h z) a₃
  obtain ⟨f,d⟩ := prepare_ok e a₂ a₃ b₂ b₃ k a₄ b₄
  have r : pile q (stream v p q).value (stream v p' (-q)).value = grid q F G := by
    ext;rw [present,inGrid,a₁,b₁]
  rw [r] at f
  refine ⟨f,?_⟩
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add a₅ (Spool.array v (-q) 6)) b₅) d) 40)
  ring_nf
  omega

end Tourney

end
end FastLDMI.Gliding
