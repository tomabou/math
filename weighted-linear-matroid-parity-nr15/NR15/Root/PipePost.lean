import NR15.Root.PipeConfirmed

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
open Hall
variable {U W L : Finset ℕ} {X : Columns F} {u₀ : ℕ → ℕ}
variable {A₁ B₁ : Columns F}

structure Post (H V : Finset ℕ) (r : ℕ → ℕ) (P : Finset ℕ) (C : Columns F)
    (S T : Finset ℕ) (A₁ B₁ X Y : Columns F) : Prop where
  rows : S ⊆ H
  cols : T ⊆ V
  table : Table S T r (upper A₁) B₁
  values : ∀ j ∈ T, ∀ i ∈ S, A₁ j i = act P i (X i) (C j)
  copy : ∀ i ∈ S, Raised r P i (X i) (Y (r i))
  empty : ∀ i ∈ S, r i ≠ i → Vanish (plus r P) (Y i)


variable (w : Slice R V A a b U W B c d H r)
    (p : Best R (Pair V A a b) P)
    (t : Tilt.Turn R V A C P E (fun _ => 0))

    (m₀ : Post H V r P C S T A₁ B₁ X Y)
    (v₀ : Routed P V E r u₀ C)
include w p t m₀ v₀

omit t v₀ in
theorem Slice.after : plus r S ⊆ U \ plus r P := by
  have h := w.light.active w.logical p.sub p.ok
  refine fun i m => mem_sdiff.mpr ⟨w.front.sub (mono m₀.rows m),?_⟩
  intro n
  rcases mem_plus.mp m with s|⟨j,s,rfl⟩
  · exact (m₀.copy _ s).free _ ((w.trial.real h (m₀.rows s)).mp n) rfl
  rcases mem_plus.mp n with b|⟨k,b,e⟩
  · by_cases x : r j = j
    · exact (m₀.copy _ s).free j (x ▸ b) rfl
    exact w.trial.free _ (m₀.rows s) x (h b)
  exact (m₀.copy _ s).free _ b e

theorem Slice.value (n : j ∈ plus r T) (m : i ∈ plus r S) (e : i < j) :
    B₁ j i = act (plus r P) i (Y i) (turn B C E j) := by
  have h := w.light.active w.logical p.sub p.ok
  have d₀ := w.confirmed p t v₀
  have b₀ : T ⊆ V ∩ H := fun _ u =>
    mem_inter.mpr ⟨m₀.cols u,m₀.rows (m₀.table.sub u)⟩
  by_cases q : j ∈ S
  · have q₀ := (m₀.table.real m₀.table.sub q).mp n
    have u := d₀.flow _ (b₀ q₀)
    have l := m₀.table.flow _ q₀
    have z (k) (p₀ : k ∈ S) (y : r k < j) :
        B₁ j (r k) = act (plus r P) (r k) (Y (r k)) (turn B C E j) := by
      rw [l.copy _ p₀,upper,ite_eq_left ((m₀.table.late _ p₀).trans_lt y),m₀.values _ q₀ _ p₀]
      exact (d₀.act_of_flow h (w.switched_top p t) (m₀.rows p₀) u (m₀.copy _ p₀)).symm
    rcases mem_plus.mp m with a|⟨k,a,rfl⟩
    · by_cases g : r i = i
      · simpa only [g] using z _ a (g.symm ▸ e)
      rw [l.blank _ a g,act,(m₀.empty _ a g).left,sub_zero,u.blank _ (m₀.rows a) g]
    exact z _ a e
  obtain ⟨k,u,rfl⟩ := (mem_plus.mp n).resolve_left (fun y => q (m₀.table.sub y))
  have a := m₀.table.sub u
  have f : r k ≠ k := fun y => q (y.symm ▸ a)
  have g := d₀.wire _ (b₀ u) f
  have b := m₀.table.wire _ u f
  rw [off_wire h g (m₀.copy _ a).free]
  rcases mem_plus.mp m with x|⟨l,x,rfl⟩
  · rw [b.one _ x,g.one _ (m₀.rows x)]
  rw [b.blank _ x,g.blank _ (m₀.rows x)]

end NR15.Root.Pipe
