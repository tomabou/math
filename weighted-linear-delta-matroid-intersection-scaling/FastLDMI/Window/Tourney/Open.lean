import FastLDMI.Window.Tourney.Divide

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

variable {s₀ t₀ : List V}

def prepare (q : V → ℤ) (g : V → V → Result ℤ) (s t : List V) :=
  let w := sweep q s t
  let n := Blocking.Emit.Seq.count t
  let l := build g (n.value+1) n.value w.value
  (⟨l.value,w.cost+n.cost+l.cost+
    steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.add,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.write]⟩ : Result (Heap V))

theorem prepare_ok (p : Cheap g) (e : s.Nodup) (v : Asc q s)
    (w : t.Nodup) (r₀ : Asc (-q) t) (k : ∀ j ∈ t, Ordered g j s)
    (y : s.length ≤ n) (z : t.length ≤ n) :
    let h := prepare q g s t
    Fit g (n.log2+1) (pile q s t) h.value ∧
      h.cost ≤ 300*(n.log2+1)*(n+1) := by
  obtain ⟨m,u⟩ := sweep_ok v r₀
  obtain ⟨a,b⟩ := build_ok q p e w k rfl (Nat.lt_succ_self _)
    (z.trans Nat.lt_log2_self.le)
  have d := b.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ z) _)
  simp only [prepare,m,Blocking.Emit.Seq.count_eq,steps,List.length_cons,List.length_nil]
  refine ⟨a,?_⟩
  rw [Nat.succ_eq_add_one] at d
  ring_nf at d ⊢
  omega

end Tourney

end
end FastLDMI.Gliding
