import NR15.Root.Painted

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

variable (s : Framed w) (v₀ : Spotted w K f) (p₀ : Painted w K f χ price a)

variable {Z Z' : List (Net.Token I F)} {t t' : Net.Token I F}
    {H : PathList I F} {Y₀ : Cards I (PathList I F)} {Y₁ : Real I (PathList I F)}
    {Q₁ : Real I (Gate I F)} {M₁ : Set (I → F)}
open DNS.Spine

structure Stretch (w : Rack I F) (a b : ℕ) (Z : List (Net.Token I F)) : Prop where
  min : 2 ≤ a
  inc : a ≤ b
  end_ : b ≤ w.width
  tags : Net.tags Z = Ico a b
  order : Net.sorted Z
  first : ∀ t ∈ Z, w.first t.2 = a
  second : ∀ t ∈ Z, w.first (w.ptr t.2) = a
  vector : ∀ t ∈ Z, w.vec t.2 = t.1.1.1
  other : ∀ t ∈ Z, w.vec (w.ptr t.2) = t.1.1.2
  label : ∀ t ∈ Z, w.label t.2 = t.1.2

def Rack.columns (w : Rack I F) (K : Matrix I I F) (f g : I → F) :=
  input (w.sheet K f) w.vec g

variable (b₀ : Stretch w a b Z)
include b₀
theorem Stretch.index (m : t ∈ Z) : t.2 ∈ Ico a b :=
  b₀.tags ▸ (Net.mem_tags.mpr ⟨t,m,rfl⟩)

theorem Stretch.transit (m : t ∈ Z) : t.2 ∈ w.via := by
  obtain ⟨h,l⟩ := mem_Ico.mp (b₀.index m)
  exact mem_Ico.mpr ⟨b₀.min.trans h,l.trans_le b₀.end_⟩

theorem Stretch.union : range a ∪ Net.tags Z = range b := by
  have := b₀.inc
  ext i
  rw [b₀.tags,mem_union,mem_range,mem_range,mem_Ico]
  omega

theorem Stretch.link (q : w.first i = a) (u : w.vec i = g) (d : I → F) :
    Net.Links (w.driver K f d) (range a) (w.columns K f d i) g := by
  subst g
  have r' := b₀.inc.trans b₀.end_
  intro k m
  have y := mem_range.mp m
  unfold Rack.columns Sheet.input
  by_cases z : k = 1
  · subst k
    rw [Function.update_self,Rack.probe]
  rw [Function.update_of_ne z]
  change w.baseRow K f i k = _
  by_cases e : k = 0
  · subst k
    rw [Rack.zero,Rack.source]
  exact Rack.row (mem_Ico.mpr ⟨by omega,y.trans_le r'⟩) (q.symm ▸ y)

theorem Stretch.vanish (q : w.first i = a) (d : I → F) (u : a ≤ j) :
    w.columns K f d i j = 0 := by
  have z := b₀.min
  unfold Rack.columns Sheet.input
  rw [Function.update_of_ne (by omega : j ≠ 1)]
  change w.baseRow K f i j = _
  by_contra e
  rcases Rack.support e with h|⟨_,h⟩ <;> omega

theorem Stretch.row (m : t ∈ Z) : w.driver K f g t.2 = emits K t.1.1.2 := by
  rw [Rack.transit (b₀.transit m),b₀.other _ m]

theorem Stretch.trace (m : t ∈ Z) : sent K t.1.1 ∈ traces K (Z.map Prod.fst) :=
  List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,rfl⟩

include s
theorem Stretch.sub : range a ⊆ w.R K f := by
  intro k m
  by_cases u : k = 0
  · subst k
    exact mem_insert_of_mem (mem_insert_self ..)
  by_cases v : k = 1
  · subst k
    exact mem_insert_self ..
  exact mem_insert_of_mem (mem_insert_of_mem (s.all (mem_Ico.mpr
    ⟨by omega,(mem_range.mp m).trans_le (b₀.inc.trans b₀.end_)⟩)))

end NR15.Root.Booth
