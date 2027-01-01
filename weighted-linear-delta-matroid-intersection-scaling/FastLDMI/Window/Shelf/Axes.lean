import FastLDMI.Window.Shelf.Here

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Shelf
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)

open Distance Numeric Numeric.Dispatch Ferry Recode Dock
variable {T I W K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
  [DecidableEq W] [Field K]
  {B : Tree T W} {S : Chart T I K} {D E : MatrixD (Axes T I) W}
  {P : Tier.Book (Axes T I) K} {Y : Tier.Bin (Axes T I) K}
  {L M : Polar.Change (Axes T I) K}
  {x y z : Store (Axes T I) K} {F J : Finset W} {t : Finset T}
  {A : Mat (Axes T I) K} {X : Matrix (Axes T I) (Axes T I) K}
  {u c θ l : ℤ} {d n N : ℕ} {i j : T} {a : Axes T I}
  {R : Axes T I → Prop} {σ τ : W → ℕ}
  {h : Axes T I → Bool}
  {β : MM.Bank} {ε γ : ℝ}
open scoped Classical

variable {U : Type} [Fintype U] [DecidableEq U] {w : W}
    {C : Finset (Axes T I)} {e : U → Axes T I} {g : Axes T I → U}
    {s : Finset U} {v : Axis U} {p : U} {Y₀ : Store U K} {H H₀ : Polar.Change U K}
    {A₀ : Matrix U U K} {κ m b r : ℕ} {j₀ : ℤ}
    {y₀ : Numeric.Face T I K} {α : I → ℤ} {f : Tier.Install.Snapshot T I K}
    {data : LDMI.Check.Data T I} {order : List W}
    {Q : Arbor.Input (Axes T I) K}

variable (q₀ : Start B D S x X n) (k₀ : Here B D S w e g s)

theorem degree (z : Numeric.Query data B y₀ F true none) (h : w ∈ F) :
    B.number y₀.chart.live w = B.degree w ∧ B.verts.card ≠ 1 := by
  obtain ⟨r,g,_,t,y⟩ := z.chosen
  have a := (t.individual (of_decide_eq_true y.symm)).2 _ h |>.2.1
  refine ⟨a,fun e => ?_⟩
  have b : B.verts = {w} := eq_singleton_iff_unique_mem.mpr
    ⟨t.subset h,fun i u => card_eq_one.mp e |>.elim fun j w₀ =>
      (mem_singleton.mp (w₀ ▸ u : i ∈ ({j} : Finset W))).trans
        (mem_singleton.mp (w₀ ▸ t.subset h : w ∈ ({j} : Finset W))).symm⟩
  have v := z.ready.shape.sum_number y₀.chart.live
  have k := z.ready.shape.sum_degree
  rw [b,sum_singleton] at v k
  have u := z.ready.shape.size
  have := z.ready.live
  omega

theorem cap (all : ∀ e, e ∈ order) (z : Numeric.Query data B y₀ F true none) (h : w ∈ F) :
    ∃ r, B.limit none order w = some r ∧ 0 < r := by
  have p := (Ruler.independent z).2.1 h
  cases k : B.limit none order w with
  | none => exact ((degree z h).2 (Numeric.Tree.limit_finite z.ready.shape all p k)).elim
  | some r => exact ⟨_,rfl,z.proper.limit z.ready.pos order w r k⟩

include q₀ in
theorem nonempty (z : Numeric.Query data B y₀ F true none) (h : w ∈ F) (b : S = y₀.chart) :
    (reach B D w).Nonempty := by
  obtain ⟨y,u⟩ := degree z h
  rw [←b] at y
  have v := q₀.valid.shape.degree_pos u ((Ruler.independent z).2.1 h)
  rw [←y] at v
  obtain ⟨i,k⟩ := Finset.card_pos.mp v
  exact ⟨_,here q₀ (mem_filter.mp k).1 (mem_filter.mp k).2⟩

include k₀
theorem local_active (h : p ∈ s) :
    ∃ i ∈ S.live, B.pos i = w ∧ e p = inl i := by
  obtain ⟨i,h₀,g⟩ := mem_image.mp ((k₀.live _).mp h)
  obtain ⟨a,b⟩ := mem_filter.mp h₀
  exact ⟨i,a,mem_singleton.mp b,g.symm⟩

theorem single : Singles (portion e g (plant S)) s := by
  intro i h
  change g ((plant S).mate (e i)) = i
  rw [Arbor.singles S _ _ ((k₀.live i).mp h),k₀.sector.right]

include q₀
theorem port : Dock.Port (twice B) (D ∘ e) w s := by
  refine ⟨twice_shape q₀.valid.shape,fun i => q₀.grid.label _,k₀.loc,?_⟩
  intro p h
  obtain ⟨i,a,b,c⟩ := local_active k₀ h
  rw [Function.comp_apply,c,←b]
  exact q₀.grid.live _ a

theorem present (h : i ∈ S.live) (j : B.pos i = w) : g (inl i) ∈ s := by
  rw [k₀.live,k₀.sector.back _ (here q₀ h j)]
  exact moving_eq h (mem_singleton.mpr j)

theorem parity : ∀ p ∈ s, (view e g x).q p % 2 = 0 := by
  intro p h
  obtain ⟨i,a,b,c⟩ := local_active k₀ h
  change x.q (e p) % 2 = 0
  rw [c,q₀.price _ a]
  omega

end Shelf

end
end FastLDMI.Gliding
