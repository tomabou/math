import Rank2.UniformForest.BalancedPath

set_option autoImplicit false
namespace Rank2.UniformForest.Balanced
open Forest Forest.Vault Online

variable {I R : Type} {L G : I → Type} {V : I → Wire}
    {A : Wire} {l : List I} {view : R → I} {γ : ∀ i, G i → L i}
    {f : ∀ i, Flow A (fun _ : L i => V i)}
    {c b n h : ℕ}

open scoped Classical
namespace Box

@[macro_inline] def join (s : Slice view l)
    (x : Box view γ (earlier l)) (y : Box view γ (later l)) : Box view γ l where
  labels := Guard.wrap fun i hi =>
    if he : i ∈ earlier l then x.labels.spec i he
    else y.labels.spec i (rest hi he)
  get r hr :=
    if h : s.slot r < s.off+s.size/2 then
      x.get r ((s.front_iff hr).mpr h)
    else y.get r (rest hr (mt (s.front_iff hr).mp h))
  valid r hr := by
    rw [Guard.spec_wrap]
    split
    · next h =>
      rw [dite_eq_left ((s.front_iff hr).mpr h)]
      exact x.valid r _
    next h =>
    rw [dite_eq_right (mt (s.front_iff hr).mp h)]
    exact y.valid r _

theorem join_eq (s : Slice view l)
    (x : Box view γ (earlier l)) (y : Box view γ (later l))
    (A : Wire) (V : I → Wire) (h : ℕ) (e : l.length ≤ 2^(h+1)) :
    (join s x y).embed A V (h+1) e =
      Vault.combine (x.embed A V h (bound₁ e)) (y.embed A V h (bound₂ e)) := by
  unfold embed Vault.combine
  congr 1
  funext j hj
  by_cases he : j ∈ earlier l <;>
    simp [join,Guard.spec_wrap,path,he] <;> rfl
end Box
end Rank2.UniformForest.Balanced
