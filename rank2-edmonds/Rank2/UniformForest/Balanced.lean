import Rank2.UniformForest.BalancedShape

/-! The register type used after packing is supplied by the same
left-to-right layout used for execution. It is independent of the
field and of every returned label. -/
set_option autoImplicit false
namespace Rank2.UniformForest.Balanced
open Forest Forest.Vault Online

variable {I R : Type} {L G : I → Type} {V : I → Wire}
    {A : Wire} {l : List I} {view : R → I} {γ : ∀ i, G i → L i}
    {f : ∀ i, Flow A (fun _ : L i => V i)}
    {c b n h : ℕ}

open OnlineLocal
universe u
variable {ι : Type u} {W : ι → Wire} {B : Wire} {α : Type}
    {z : α → ι} {g : Flow B W}

theorem room {C : Wire} (d : Layout view l) (hn : l.length ≤ n)
    (s : Shape C (levels l.length)) :
    Charge (Run.step () (s.fee+(Layers.binary (d.stream.size+1)).work+24))
      (1024*(n+1)) := by
  have ha := s.work
  have hb := levels_upper l.length
  have ht := (Layers.binary_ok (d.stream.size+1)).2.work
  have hp : Sparse.levels (d.stream.size+1) ≤ d.stream.size+3 :=
    (Nat.succ_le_succ (Nat.log_le_self ..)).trans (by omega)
  have hs : d.stream.size=l.length := (Slice.full d).length
  unfold Rank2.width at hb
  unfold price at ht
  exact ⟨by simp only [Run.step];omega,rfl⟩

@[macro_inline] def withWire (d : Layout view l) (hn : l.length ≤ n) (A : Wire) (V : I → Wire)
    (actual : R → Wire) (hv : ∀ r, actual r = V (view r))
    (e : ∀ w : Wire, (∀ v : Box view γ l, w = (v.value A V).wire) →
      FF' g z c b) : FF' g z c (b+1024*(n+1)+1) := by
  let s := Shape.imagine d A actual hv
  exact FF'.charge _ (room d hn s) (e s.out fun _ => s.wire)

end Rank2.UniformForest.Balanced
