import FastLDMI.TS2.Direct.Pure
import FastLDMI.TS2.Compress.Weighted

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Direct

open Genuine
variable {V U G W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    [Fintype G] [DecidableEq G] {g : V → G} {h : Heads g} {k : V}
    {T : Table V K} {R : Table.Tables g K} {d : Finset V} {r f : V → K}
    {s : Shelf h K} {u : Record V K} {l : ℤ} {B : Matrix V V K}
    {p : ∀ i, s.Label i} {C : Change V K} {a : Arms.Allowed g}
    {pass : (∀ i, Ports h K i) → Prop}

structure Solution (u : Record V K) (k : V) (s : Slots V) (B : Matrix V V K) (f : V → K) :
    Prop where
  spare : k ∉ u.indices
  pos : ∀ i ∈ u.indices, 0 < u.height i
  packed : ∀ i ∈ u.indices, ∀ v, 0 < v → v < u.height i →
    ∃ j ∈ u.indices, u.height j = v
  free : Free u.vector u.indices
  supp : ∀ i ∈ u.indices, Supp s.usable (u.vector i)
  orth : ∀ i ∈ u.indices, f ⬝ᵥ u.vector i = 0
  legal : ∀ i ∈ u.indices, s.Allowed (u.pick i)
  used : ∀ i ∈ u.indices, u.pick i ≠ ∅
  exact : ∀ i ∈ u.indices, ∀ y, s.Success B f (u.pick i) y ↔ y ⬝ᵥ u.vector i ≠ 0

theorem chosen {s : Slots V} {w : V → ℕ} (o : Compress.Optimal s w B f univ k u)
    (a : s.Total B f)
    (y : Compress.Priority u.indices (Compress.score s.height ∘ u.pick) u.height) :
    Solution u k s B f := by
  refine ⟨by simp [o.indices],y.pos,y.packed,o.free a,?_,o.orth,?_,o.used a,o.exact⟩
  · intro i _ j n
    exact (n (by rw [a.all];exact mem_univ _)).elim
  exact fun i m => ⟨by rw [a.all];exact subset_univ _,o.valid i m⟩

variable {s : Slots V} {E : Matrix V V K}

theorem extend_good (w : Free E s.usable) (e : f k = 1)
    (p : Solution u k s B (E *ᵥ f)) :
    Free (extendRows k E u) (insert k u.indices) := by
  intro z
  obtain ⟨y,t⟩ := p.free z
  obtain ⟨r,m⟩ := w y
  let a := -r k
  have d : (r + a • f) k = 0 := by simp [a,e]
  refine ⟨r + a • f + z k • Star.unitVec K k,fun i h => ?_⟩
  rw [extendRows_row,dotProduct_comm,add_dotProduct,smul_dotProduct,Star.unit_dot]
  split
  · rename_i q
    subst i
    rw [Star.dot_unit,d,Star.delta,if_pos rfl,smul_eq_mul,mul_one,zero_add]
  · rename_i q
    have v := (mem_insert.mp h).resolve_left q
    rw [readback s k E u i (p.supp _ v) f (p.orth i v) y r m a d,t _ v]
    simp [liftArm]



end Direct

end
end FastLDMI.TS2
