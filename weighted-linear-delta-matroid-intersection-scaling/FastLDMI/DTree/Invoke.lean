import FastLDMI.DTree.Extras

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open Tier Arbor Tier.Traverse Tier.Stream Polar.Frontier
variable {W : Type} [Fintype W] [DecidableEq W]
    {ρ : W → V} {o h : W} {x y : Traverse.State V K} {s : Traverse.Entry V K}
    {k t m : ℕ} {σ : V ≃ Fin m} {J : Jobs V K k} {policy : Policy}
    {z : Route.Locus policy J}

open MM Arms.Dag

variable {α : Fin k} {p : Processor K} {M N : ℕ} {U : ℝ} {exec : Inquiry V K}
    {φ : V → ℕ} {r : W → K}

/-! # The query to one prepared local node -/

def invoke (p : Processor K) (exec : Inquiry V K) (s : Traverse.Entry V K)
    (v : Index W) (ρ : W → V) (o : W) (u : Registry (down s ρ))
    (b : Matrix Bool Bool K × Matrix Bool W K) : Result (Answer W K) :=
  p v u.labels u.head b.1 b.2 (crossed s ρ) u.busy o (subcalls exec ρ u)

set_option maxHeartbeats 500000 in
theorem invoke_ok (eng : Engine K p N M U) (z : Route.Locus policy J)
    (n : Fintype.card W ≤ N) (w : Warp (J α) ρ o h)
    (resp : Responds z σ α.isLt.le U M exec) (v : Index W)
    (u : Registry (down (J α) ρ)) (f : ∀ i, ρ (u.head i).val = i.val)
    (g : Assigned z α ρ u) (m : Registry.Active J α ρ u)
    (d : r ≠ 0) (b : Matrix Bool Bool K × Matrix Bool W K)
    (e : let y := r ᵥ* wire (J α) ρ o h
         b = (bar (y o),look o (pulledRow (J α) ρ o) y)) :
    let x := invoke p exec (J α) v ρ o u b
    let a := react (J α) ρ o h x.value
    Claim z σ α.isLt ρ h (r h ≠ 0) a ∧ r ⬝ᵥ a.ray ≠ 0 ∧
      ((x.cost+extras (small (down (J α) ρ)) (Fintype.card W) (area (J α)):ℕ):ℝ) ≤
      U * (reserve M J (α.val+1) ρ a:ℝ) := by
  let s := J α
  let y := r ᵥ* wire s ρ o h
  let hold := r h ≠ 0 ∧ s.frame = none
  let post := requires z σ α.isLt.le ρ u.head hold
  let fee := price U M J α ρ (down s ρ)
  let ask := subcalls exec ρ u
  have t := z.step α
  have u₀ : y ≠ 0 := (w.valid t).nonzero d
  have k : hold → y o ≠ 0 := by
    rintro ⟨j,m⟩
    rw [show y = r from by unfold y; rw [wire_eq _ _ _ m,vecMul_one],w.center t m]
    exact j
  have a₀ : Alt (crossed s ρ) := tight_alt (w.alt t) _
  have q := offers (a:=u.head) (w.force t f) u₀
  obtain ⟨c,s₀,t₀⟩ := eng.exec (a:=u.head) (F:=look o (pulledRow s ρ o) y)
    (w:=u.busy) (post:=post) (fee:=fee) (ask:=ask)
    n v u.labels o (bar_alt (y o)) a₀ q hold
    (fun m => empty_case _ (k m) _ _) (calls_paid g resp hold)
    (defaults g m eng.large _ _) (hollows g m _ _)
  obtain ⟨a₁,a₂⟩ := accepted (r:=r) (a:=u.head) (c:=c) w z σ s₀
  rw [e]
  exact ⟨a₁,a₂,charged z w m s₀.chosen eng.large t₀⟩

end
end FastLDMI.DTree
