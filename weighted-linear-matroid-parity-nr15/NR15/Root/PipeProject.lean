import NR15.Root.PipeBest

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Pipe
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F : Type} [Field F] {P Q R V H G S T D E : Finset ℕ}
  {i j k l m n : ℕ} {r : ℕ → ℕ}
  {A B C Y : Columns F} {a b c d u v x y : Col F}

structure Raised (r : ℕ → ℕ) (P : Finset ℕ) (i : ℕ) (x y : Col F) : Prop where
  free : ∀ j ∈ P, r j ≠ r i
  copy : ∀ j ∈ P, y (r j) = x j
  zero : ∀ j ∈ P, r j ≠ j → y j = 0

variable (w : Tried R V r A B a b c d)
    (p : P ⊆ R) (q : Pair V A a b P)
include w p q


theorem Tried.project (h : i ∈ R) (v : Project V A a b P i x) (z : Raised r P i x y) :
    Project (plus r V) B c d (plus r P) (r i) y := by
  have u := w.injective p q
  have eq {s t : Col F} (g : Flow R r s t) (f : DP.read P x s = s i) :
      DP.read (plus r P) y t = t (r i) := by
    rw [w.pick p u g,g.copy _ h]
    exact (read_congr z.copy (fun _ _ => rfl)).trans f
  refine ⟨?_,eq w.left v.first,eq w.right v.second⟩
  intro j m
  obtain ⟨a₀,b₀⟩ := mem_inter.mp m
  by_cases n : j ∈ R
  · have f := (w.real w.sub n).mp b₀
    exact eq (w.flow _ f) (v.transit _ (mem_inter.mpr ⟨(w.real p n).mp a₀,f⟩))
  obtain ⟨k,t,rfl⟩ := (mem_plus.mp a₀).resolve_left (fun m => n (p m))
  have d₀ : r k ≠ k := fun e => n (e.symm ▸ p t)
  have l := w.wire _ (w.transit _ (p t) d₀) d₀
  rw [w.unit p u l _ t,z.zero _ t d₀,l.blank _ h]

theorem Tried.row_zero (h : i ∈ R) (d₀ : r i ≠ i) (z : ∀ j ∈ P, r j ≠ r i)
    (t : Vanish (plus r P) y) : Project (plus r V) B c d (plus r P) i y := by
  refine ⟨?_,(t.left _).trans (w.left.blank _ h d₀).symm,
    (t.left _).trans (w.right.blank _ h d₀).symm⟩
  intro j m
  rw [t.left]
  obtain ⟨a₀,b₀⟩ := mem_inter.mp m
  by_cases n : j ∈ R
  · exact ((w.flow _ ((w.real w.sub n).mp b₀)).blank _ h d₀).symm
  obtain ⟨k,g,rfl⟩ := (mem_plus.mp a₀).resolve_left (fun m => n (p m))
  have f : r k ≠ k := fun e => n (e.symm ▸ p g)
  rw [(w.wire _ (w.transit _ (p g) f) f).one _ h,ite_eq_right (z _ g).symm]

theorem Tried.act_of_flow (h : i ∈ R) (f : Flow R r u v) (z : Raised r P i x y) :
    act (plus r P) (r i) y v = act P i x u := by
  rw [act,act,f.copy _ h,w.pick p (w.injective p q) f]
  exact congrArg (u i - ·) (read_congr z.copy (fun _ _ => rfl))

omit w p q in
theorem off_wire (p : P ⊆ R) (f : Pulse R r (r j) v) (m : ∀ k ∈ P, r k ≠ r j) :
    act (plus r P) i y v = v i := by
  have a : Vanish (plus r P) v := by
    intro l h
    rcases mem_plus.mp h with u|⟨k,u,rfl⟩
    · rw [f.one _ (p u),ite_eq_right (m _ u)]
    exact f.blank _ (p u)
  rw [act,a.right,sub_zero]

end NR15.Root.Pipe
