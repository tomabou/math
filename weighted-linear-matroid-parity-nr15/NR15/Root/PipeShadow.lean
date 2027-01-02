import NR15.Root.PipeSlice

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

/-- A set of physically exposed positions. Columns omitted by an earlier
sweep are zero from all exposed predecessors. -/
structure Exposed (R V : Finset ℕ) (A : Columns F) (L : Finset ℕ) : Prop where
  sub : L ⊆ R
  base : R \ V ⊆ L
  quiet : ∀ j ∈ V, j ∉ L → ∀ i ∈ L, i < j → A j i = 0

theorem exposed_all (R V : Finset ℕ) (A : Columns F) (s : V ⊆ R) : Exposed R V A R :=
  ⟨Subset.refl _,sdiff_subset,fun _ v n => False.elim (n (s v))⟩

theorem Exposed.spark (v : Exposed R V A L) (p : Spark L (V ∩ L) A H) :
    Spark R V A H := by
  refine ⟨p.sub.trans v.sub,?_,?_⟩
  · intro i m
    exact p.source (mem_sdiff.mpr ⟨v.base m,fun t => (mem_sdiff.mp m).2 (mem_inter.mp t).1⟩)
  intro j n
  by_cases q : j ∈ L
  · exact p.lit _ (mem_inter.mpr ⟨n,q⟩)
  exact iff_of_false (fun u => q (p.sub u))
    (fun ⟨i,t,g,e⟩ => e (v.quiet _ n q _ (p.sub t) g))

theorem Exposed.light (v : Exposed R V A L) (t : Triangle R V A)
    (p : Hall.Light L (V ∩ L) A H) : Hall.Light R V A H := by
  refine ⟨p.sub.trans v.sub,?_,?_,?_⟩
  · intro i m
    exact p.base (mem_sdiff.mpr ⟨v.base m,fun t => (mem_sdiff.mp m).2 (mem_inter.mp t).1⟩)
  · intro j m h i n
    by_cases q : j ∈ L
    · exact p.quiet _ (mem_inter.mpr ⟨m,q⟩) h _ n
    rcases lt_or_ge i j with e|e
    · exact v.quiet _ m q _ (p.sub n) e
    exact t _ m _ (v.sub (p.sub n)) e
  intro j h
  obtain ⟨a,b⟩ := mem_inter.mp h
  exact p.lit j (mem_inter.mpr ⟨mem_inter.mpr ⟨a,p.sub b⟩,b⟩)

theorem Front.keep (w : Front R V A S) (h : Hall.Light R V A H)
    (d₀ : ∀ j ∈ V ∩ H, ∀ i ∈ H, B j i = A j i) :
    Front H (V ∩ H) B (H ∩ S) := by
  refine ⟨inter_subset_left,?_,?_⟩
  · intro i m
    obtain ⟨u,z⟩ := mem_sdiff.mp m
    exact mem_inter.mpr ⟨u,w.base (mem_sdiff.mpr ⟨h.sub u,fun v => z (mem_inter.mpr ⟨v,u⟩)⟩)⟩
  intro j m i n q
  obtain ⟨u,v⟩ := mem_inter.mp m
  rw [d₀ _ u _ n]
  exact w.cross _ (mem_inter.mpr ⟨(mem_inter.mp u).1,(mem_inter.mp v).2⟩) _ (h.sub n)
    (fun t => q (mem_inter.mpr ⟨n,t⟩))

end NR15.Root.Pipe
