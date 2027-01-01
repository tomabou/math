import FastLDMI.Window.Point.Pivot

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Point
open Cruise SpanRun Transit
open Tier.Sectional (remainder remainder_between)
open Canopy (cut Deep mem_cut)
open DTree (Index)
open Patch Foil Total Watch
open MM (Result)
open Polar.Port
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j k : V} {F J t : Finset V} {m : V → V} {q : V → ℤ}
  {u θ c : ℤ} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {A B X : Matrix V V K} {M L : Polar.Change V K}
  {x y z : Store V K} {v : Axis V} {u₀ : Axis (H V)} {n b d : ℕ}
  {R T : V → Prop} {D δ : Decision V K} {order : List V} {κ : ℕ}
  {f g : V → K} {z₁ : Trace (H V)} {r : H V → ℕ} {s : State (H V) K}

variable {a : V → Star.Kind} {l : ℤ} {f₀ g₀ k₀ : V → K}
  {ρ : V → V → Result K} {π : Plate V K}

variable (h : Open P Y R t c θ x L a z₁)
    (σ : Designed x z₁ a f)
    (k₁ : 0 ≤ l) (τ : Slot x a g l)
    (o : Safe x.m a (prices x.m a x.q l)
      ((Carry.pending x.m g).transformed (contact x f l)))
include h σ k₁ τ o

theorem forced (i : V) : g i = instant x.m x.q f l i := by
  by_cases e : due x.m x.q a i ∧ Cruise.delay x.m x.q i = 2*l
  · have j₀ := identify h.force e.1
    rw [instant,if_pos e.2,σ.entries _ e.1]
    exact solve h.force h.priced h.calm σ j₀ e.1
      (fun i j => h.available.cache.border i j trivial trivial) τ e.2 o
      (forced (anchor z₁ i))
  have g₁ : g i = 0 := by
    by_contra v
    exact e (τ.dueAt h.force.flow k₁ v)
  rw [g₁,instant]
  split
  · rename_i j
    symm
    by_contra v
    exact e ⟨⟨(σ.scheduled.shear v).1,(σ.scheduled.shear v).2,σ.scheduled.later v⟩,j⟩
  rfl
termination_by z₁.stamp (inl i)
decreasing_by exact j₀.early

theorem clear : Cruise.event x a f l := by
  have u : g = instant x.m x.q f l := funext (forced h σ k₁ τ o)
  unfold Cruise.event contact
  rw [σ.scheduled.sum h.force.flow,add_transformed h.force.flow.fixed,← u]
  exact o

end Point

end
end FastLDMI.Gliding
