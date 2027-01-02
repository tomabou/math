import NR15.Root.Rack

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Booth
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Loom NR15.DP NR53.Skew Matrix Module
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {v : ℕ → I → F} {f g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {K : Matrix I I F} {owner : I → I} {ρ : I → ℕ} {G : Finset I} {e : I → ℕ}
    {X D V R : Finset ℕ} {S T Q U : Finset I}
    {J J₁ J₂ : Net.Plan} {B : Block I F} {W : Stages I F} {Y : Sequence I F}

variable {w : Rack I F}

/-- Structural invariants independent of the field operations used in the table. -/
structure Framed (w : Rack I F) : Prop where
  min : 2 ≤ w.width
  bounded : ∀ i ∈ w.pegs, 1 < i ∧ i < w.free
  inside : w.via ⊆ w.pegs
  pointer : ∀ i ∈ w.via, w.ptr i ∈ w.pegs
  starts : ∀ i ∈ w.pegs, 2 ≤ w.first i ∧ w.first i ≤ w.width ∧ w.first i ≤ i
  root : Heads w.pegs w.root
  copy : ∀ i ∈ w.pegs, w.first (w.root i) = w.first i ∧ w.vec (w.root i) = w.vec i
  lone : ∀ i ∈ w.pegs, w.width ≤ i → w.root i = i
  fst : w.label 0 = ∅
  snd : w.label 1 = ∅

def Spotted (w : Rack I F) (K : Matrix I I F) (f : I → F) :=
  ∀ i ∈ w.named K f, Present (Symbol.normal (w.X K f)) (w.baseRow K f i)

structure Painted (w : Rack I F) (K : Matrix I I F) (f : I → F)
    (χ : I → Bool) (price : I → ℤ) (a : ℕ) : Prop where
  shade : Hubs.MonoRow (tonesAt χ price) w.tone f
  grade : Graded K (tonesAt χ price) Rack.revTone
  wire : ∀ i ∈ w.pegs, Hubs.MonoRow (tonesAt χ price) (terms w.wire i) (w.vec i)
  bound : ∀ i ∈ w.pegs, (w.wire i).1 < a

variable (s : Framed w)
include s

theorem Framed.pegs : w.V K f ⊆ w.pegs := by
  intro i m
  rcases mem_union.mp m with m|m
  · exact Rack.peg (mem_inter.mp m).2
  exact Rack.occ m

theorem Framed.all : w.via ⊆ w.V K f := by
  intro i m
  by_cases t : i ∈ w.named K f
  · exact mem_union_left _ (mem_inter.mpr ⟨m,t⟩)
  exact mem_union_right _ (mem_sdiff.mpr ⟨s.inside m,t⟩)

theorem Framed.heads : Heads (w.named K f) (w.sheet K f).link := by
  have cp (i) (m : i ∈ w.named K f) : w.baseRow K f (w.root i) = w.baseRow K f i := by
    obtain ⟨t,z⟩ := s.copy _ (Rack.peg m)
    ext k
    simp only [Rack.baseRow,t,z]
  have p (i) (m : i ∈ w.named K f) : w.root i ∈ w.named K f := by
    obtain ⟨j,_,z⟩ := (mem_filter.mp m).2
    exact Rack.ordinary (s.root.mem _ (Rack.peg m)) (by rwa [cp i m] : w.baseRow K f (w.root i) j ≠ 0)
  constructor
  · intro i m
    rw [Rack.link m]
    exact p i m
  · intro i m
    rw [Rack.link m,Rack.link (p i m)]
    exact s.root.fixed _ (Rack.peg m)
  intro i m
  rw [Rack.link m]
  exact s.root.low _ (Rack.peg m)

theorem Framed.copies (m : i ∈ w.named K f) :
    w.baseRow K f ((w.sheet K f).link i) = w.baseRow K f i := by
  obtain ⟨t,z⟩ := s.copy _ (Rack.peg m)
  rw [Rack.link m]
  ext k
  simp only [Rack.baseRow,t,z]

theorem Framed.native : Native (w.sheet K f) w.vec := by
  intro i m
  rw [Rack.link m]
  exact (s.copy _ (Rack.peg m)).2

theorem Framed.before (m : i ∈ w.pegs) (d : w.baseRow K f i j ≠ 0) : j < i := by
  rcases Rack.support d with rfl | ⟨_,e⟩
  · exact (show 0 < 1 by decide).trans (s.bounded _ m).1
  exact e.trans_le (s.starts _ m).2.2

variable (v₀ : Spotted w K f)
include v₀

theorem Framed.board :
    Backdrop (w.R K f) (w.V K f) (w.X K f) (w.D K f) (w.named K f) (w.baseRow K f) := by
  refine ⟨fun _ m _ _ z => by_contra fun h => z.not_gt (s.before (s.pegs m) h),
    fun _ m => (s.bounded _ (s.pegs m)).1,rfl,rfl,?_,inter_subset_right,v₀,
    fun _ m _ _ z => by_contra fun h => z.not_gt (s.before (Rack.peg m) h),
    fun _ t _ _ _ => Rack.silent t⟩
  exact disjoint_left.mpr fun _ m t => (mem_sdiff.mp t).2 (mem_inter.mp m).2

theorem Framed.registry :
    Registry (shell (w.X K f)) (w.X K f) (w.X K f) ∅ (w.named K f) (w.baseRow K f)
      (w.sheet K f).link := by
  have y := (s.board v₀).scene
  have h : Symbol.keep (w.D K f) (w.baseRow K f) = ∅ := by
    simp [Symbol.keep,Rack.one]
  rw [h,union_empty] at y
  refine ⟨s.heads,y,inter_subset_right,v₀,(s.board v₀).upper,?_⟩
  intro i m
  rw [s.copies m]
  exact ⟨1,Line.refl _ _ _⟩

end NR15.Root.Booth
