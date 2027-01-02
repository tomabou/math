import NR15.Root.HallFileCast

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hall
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {I F : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {P V R : Finset ℕ} {A C : Columns F} {a b c d : Col F}
    {v : ℕ → I → F} {Y : ℕ → Finset I} {t : Bool → I}
    {S T U Q X Z : Finset I} {i j k : ℕ} {l m r : I} {α β : Bool}
    {x y z g f : I → F} {h : I → I} {ρ : I → ℕ}
    {L M N : Flag.Sequence I F} {u : Flag.Note I F}

variable {o : Role I F} {e : ℕ → Role I F}
open Role

variable {E J D H : Finset ℕ}

variable {k₀ d₀ : I → I} {i₀ j₀ p₀ q₀ : I} {S₀ T₀ U₀ X₀ Y₀ : Finset I}


variable {e' : ℕ → Role I F} {q : Section I F}

structure Spike (K : Matrix I I F) (h : I → I) (ρ : I → ℕ) (S U : Finset I)
    (R V J : Finset ℕ) (e : ℕ → Role I F) (q : Section I F) : Prop where
  file : File K h ρ S U R V e
  bound : Range V e
  pack : Pack K h ρ q J e
  yard : Yard K h (S ∪ q.axes)
  apart : Disjoint (S ∪ q.axes) U
  off : Disjoint S q.axes
  wall : ∀ i ∈ V, ∀ x, Unseen (domain e i) (weight e i) x →
    ∀ l ∈ q.axes, (K *ᵥ x) l = 0
  order : ∀ i ∈ R, ∀ j ∈ J, i < j

variable (w : Spike K h ρ S U R V J e q)
include w

theorem Spike.units : (R ∪ J) \ (V ∪ J) = R \ V := by
  ext i; simp only [mem_sdiff,mem_union]
  have t : i ∈ R → i ∉ J := fun p y => (w.order _ p _ y).false
  tauto

theorem Spike.cut (p : i ∈ R) (d : j ∈ J) : Disjoint (e i).area (e j).area := by
  rw [w.pack.area d]
  by_cases a : i ∈ V
  · exact w.off.mono_left (w.file.bounded _ a)
  exact (w.apart.symm.mono_left (w.file.source_area (mem_sdiff.mpr ⟨p,a⟩))).mono_right
    subset_union_right

theorem Spike.ne (p : i ∈ R) (d : j ∈ J) : (e i).area ≠ (e j).area :=
  fun r => disjoint_left.mp (w.cut p d) (w.file.atPin p) (r ▸ w.file.atPin p)

theorem Spike.exposed (g₀ : Pipe.Exposed R V (logical K e (incoming e)) H) :
    Pipe.Exposed (R ∪ J) (V ∪ J) (logical K e (incoming e)) (H ∪ J) := by
  refine ⟨union_subset_union g₀.sub (Subset.refl _),w.units.subset.trans
    (g₀.base.trans subset_union_left),?_⟩
  intro j d h i t l
  have p := (mem_union.mp d).resolve_right (fun q => h (mem_union_right _ q))
  have a := (mem_union.mp t).resolve_right (fun q =>
    (w.order _ (w.file.sub p) _ q).not_ge l.le)
  exact g₀.quiet _ p (fun q => h (mem_union_left _ q)) _ a l

theorem Spike.range : Range (V ∪ J) e := by
  have b := w.file.sub
  refine ⟨?_,?_,fun i y => (mem_union.mp y).elim (w.bound.localAt i) (w.pack.localAt i)⟩
  · intro i p j y k z d f s
    rcases mem_union.mp p with a|a <;> rcases mem_union.mp z with c|c
    · exact w.bound.interval _ a _ ((mem_union.mp y).resolve_right
        (fun v => (w.order _ (b c) _ v).not_ge f.le)) _ c d f s
    · exact (w.ne (b a) c s).elim
    · exact (w.ne (b c) a s.symm).elim
    have t := (mem_union.mp y).resolve_left (fun v => (w.order _ (b v) _ a).not_ge d.le)
    rw [w.pack.area a,w.pack.area t]
  intro i p j y T l m x z
  rcases mem_union.mp p with a|a <;> rcases mem_union.mp y with c|c
  · exact w.bound.unique _ a _ c _ _ _ x z
  · exact (w.ne (b a) c (congrArg area (x.trans z.symm))).elim
  · exact (w.ne (b c) a (congrArg area (z.trans x.symm))).elim
  exact w.pack.unique _ a _ c _ _ _ x z

end NR15.Root.Hall
