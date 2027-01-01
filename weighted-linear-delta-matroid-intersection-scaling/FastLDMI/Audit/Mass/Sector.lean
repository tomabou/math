import FastLDMI.Audit.Mass.Basic
import FastLDMI.Window.Recode.Join
import FastLDMI.Window.Recode.Base

/-! # Local changes of prices in the disjoint sectors of an individual move -/

open Finset LDMI Sum
namespace FastLDMI.Audit.Mass
open Polar
noncomputable section
variable {V K : Type} [Fintype V] {q r : V → ℤ} {a : ℕ}

open Arbor Gliding
variable {U : Type} [DecidableEq V] [Fintype U] [DecidableEq U]
    {C : Finset V} {e : U → V} {g : V → U}
    {x y z : Store V K} {t : Store U K} {w : ℤ}

theorem block_total (s : Recode.Zone (· ∈ C) e g) (q : V → ℤ) :
    ∑ i ∈ C, |q i| = mass (q ∘ e) := by
  have j : C = univ.image e := by
    ext i
    rw [mem_image]
    exact ⟨fun k => ⟨g i,mem_univ _,s.back _ k⟩,
      fun ⟨a,_,v⟩ => v ▸ s.mem a⟩
  rw [j,sum_image s.inj.injOn]
  rfl

theorem weld [Field K] (s : Recode.Zone (· ∈ C) e g)
    (v : ∀ i, i ∈ C → y.q i = x.q i)
    {A : Matrix V V K} {k : Store V K}
    (b : Recode.Welded (· ∈ C) y k z A)
    (a : k.q = t.q ∘ g)
    (r : mass t.q ≤ mass (x.q ∘ e) + w) :
    mass z.q ≤ mass y.q + w := by
  have l : (z.q ∘ e) = t.q := by
    funext i
    rw [Function.comp_apply,(b.inside _ (s.mem i)).2.1,a]
    change t.q (g (e i)) = _
    rw [s.right]
  have h : (y.q ∘ e) = x.q ∘ e := funext fun i => v _ (s.mem i)
  have k : (∑ i ∈ Cᶜ, |z.q i|) = ∑ i ∈ Cᶜ, |y.q i| :=
    sum_congr rfl fun i p => congrArg abs (b.outside i (mem_compl.mp p)).2.1
  unfold mass
  rw [←sum_add_sum_compl C (fun i => |z.q i|),←sum_add_sum_compl C (fun i => |y.q i|),
      block_total s,block_total s,l,h,k]
  omega


end
end FastLDMI.Audit.Mass
