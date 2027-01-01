import FastLDMI.Crest.Shift

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Crest
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u v : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {w : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {r : V → Twig V K} {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Crossing Stash
open Small Motion Stability Tower
open scoped Classical
variable {G : Finset V} {d : Decision V K} {α : ℤ} {μ : V → V}
variable {g : Grove.Code.Result V K} {o' : Event V K} {ζ : Option (Event V K)}
variable {W : Type} [Fintype W] [DecidableEq W] {R : Matrix W V K}
variable [DecidableEq K]
local notation "wing" => (Stash.base C x d h)
local notation "mid" => (Grove.layer C P.mate x d 1)
local notation "next₀" => (Grove.next C P.mate x d 1)
local notation "out" => (Grove.clean C P.mate x d 1)
local notation "root₀" => (peak wing h out)
local notation "prev₀" => (peak wing h x)


theorem legal (a₀ : Crown C x o) (z : Forest P (inside C) x L) :
    Shear.Legal o.scope o := by
  have c := a₀.real z
  obtain ⟨l,f,b,r,w,u⟩ := a₀.fork
  rw [w] at c
  cases c with
  | fork v _ =>
    have d : o.row = fun i => if i ∈ o.scope then f i else 0 := congrArg Event.row u
    refine ⟨Subset.refl _,a₀.hub,by simp only [d,if_pos a₀.hub]; exact v.ready.1,?_⟩
    exact fun i b => by_contra fun h => b (by simp only [d,if_neg h])

theorem column (R : Matrix W V K) (j : W) (i : V) (q₀ : o.row o.hub = 1) :
    (R * (Veil.act o)⁻¹) j i = R j i -
      (if i = o.hub then 0 else o.row i) * R j o.hub := by
  rw [← Shear.map_true q₀,Shear.map,Shear.right,Shear.dir]
  split <;> simp <;> ring

theorem old_column (R : Matrix W V K) (j : W) (i : V) (q₀ : o.row o.hub = 1) :
    (R * (Veil.act o)) j i = R j i +
      (if i = o.hub then 0 else o.row i) * R j o.hub := by
  rw [← Shear.map_false q₀,Shear.map,Shear.right,Shear.dir]
  split <;> simp [mul_comm]

variable (z₀ : Scene P C x L) (w₀ : Hunt.Action x.m x.B x.q α f C d)
  (k₀ : Huge M a C x d h)
include z₀ w₀ k₀

variable {g₀ : V → K}

theorem new_row (r₀ : i ∈ wing) (t : h ≠ i) (g : (next₀).nodes h = .fork l g₀ b r) :
    (root₀).row i = (Prune.shear univ next₀).row i + g₀ i := by
  have p := prune g
  change (out).nodes h = _ at p
  rw [peak_at p]
  have y : (next₀).m i = h := remove z₀ w₀ k₀ r₀
  change (if i ∈ wing then Prune.row next₀ i else 0) = _
  rw [if_pos r₀,Prune.join g (mem_univ _) y,combine,Pi.add_apply,Pi.sub_apply,Star.delta,
    if_neg t,sub_zero]


end
end FastLDMI.Crest
