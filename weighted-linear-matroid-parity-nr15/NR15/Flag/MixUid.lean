import NR15.Flag.MixColor
import NR15.Flag.MixBag
import NR15.Root.Enumeration
import NR15.Tier.FoldRaw
/-! Reindexing physical address lists by their persistent UID. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Mix
open NR53 NR15.Run NR15.Flag.Numerical Finset Module
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

variable {P P' Q Q' R R' : Reg F N} {a b b₁ : Shelf}
    {B : Form F N} {A G H : Grid F} {u v : Fin N → F}

open Ordered Bundle Weave Crossing
variable {s : Fin N → ℤ} {uid : Fin N → ℕ} {Z : Beam.Surface F N}
    {d : Mem (Pulse.Event F)} {X : Mem Bundle.Packet} {z w w₀ : Mem ℕ}
    {Y : Lace.Vectors F N}

open NR15.Tier.Fold

def applyIds (M : Mem ℕ) (a : Ids) : Ids := (a.1,tab 0 a.1 (M ∘ a.2))
def rekey (M : Mem ℕ) (a : Shelf) : Shelf := (applyIds M a.1,applyIds M a.2)

variable {M : Mem ℕ} {e : Ids} {D : Finset (Fin N)}
theorem applyIds_at (p : i < e.1) : (applyIds M e).2 i = M (e.2 i) :=
  tab_in _ _ p

theorem applyIds_mem (n : Names e D) (v : ∀ i ∈ D, M i.val = uid i) :
    j ∈ Tile.names (applyIds M e) ↔ ∃ i ∈ D, uid i = j := by
  constructor
  · intro t
    obtain ⟨k,h,rfl⟩ := mem_image.mp t
    have l : k < e.1 := mem_range.mp h
    obtain ⟨q,u,w⟩ := mem_image.mp (n.get l)
    refine ⟨q,u,?_⟩
    rw [applyIds_at l,← w,v _ u]
  rintro ⟨q,h,rfl⟩
  obtain ⟨k,l,g⟩ := n.exists (mem_image.mpr ⟨q,h,rfl⟩)
  exact mem_image.mpr ⟨k,mem_range.mpr l,(applyIds_at l).trans ((congrArg M g).trans (v _ h))⟩

theorem applyIds_simple (n : Names e D) (v : ∀ i ∈ D, M i.val = uid i)
    (g : Function.Injective uid) : simple (applyIds M e) := by
  intro i h j u t
  have p : i < e.1 := mem_range.mp h
  have l : j < e.1 := mem_range.mp u
  obtain ⟨k,q,w⟩ := mem_image.mp (n.get p)
  obtain ⟨r,y,z⟩ := mem_image.mp (n.get l)
  rw [applyIds_at p,applyIds_at l,← w,← z,v _ q,v _ y] at t
  exact n.inj h u (w.symm.trans ((congrArg Fin.val (g t)).trans z))

def coloured (s : Fin N → ℤ) (D : Finset (Fin N)) (a : Shelf) :=
  ∀ c, Names (get a c) (D.filter (Beam.want s c))

theorem coloured_body {x : NR53.Front.Cabinet F} {p : NR53.Phys.Bands.Level.Sound N x}
    {q : Slot x} {L : NR15.Tier.Fold.Lists} (v : Listed p q L)
    (d : ∀ i, s i = 1 ↔ i.val < NR53.Phys.Bands.Level.count x) :
    coloured s (Body p q) (body L,bodyRows L) := by
  intro c
  cases c
  · rw [show (Body p q).filter (Beam.want s false) = Body p q by
      ext i; simp [Beam.want]]
    exact v.body
  rw [show (Body p q).filter (Beam.want s true) = NR15.Tier.Fold.black x (Body p q) by
    ext i; simp [Beam.want,d,NR15.Tier.Fold.black]]
  exact v.bodyRows

theorem get_rekey : get (rekey M a) c = applyIds M (get a c) := by cases c <;> rfl

theorem coloured.lists (h : coloured s D a) (v : ∀ i ∈ D, M i.val = uid i)
    (g : Function.Injective uid) (c : Bool) :
    Beam.Lists uid s c (↑D) (get (rekey M a) c) := by
  rw [get_rekey]
  have q : ∀ i ∈ D.filter (Beam.want s c), M i.val = uid i :=
    fun i p => v i (mem_filter.mp p).1
  refine ⟨g,applyIds_simple (h _) q g,?_,?_⟩
  · intro i
    rw [applyIds_mem (h c) q]
    exact ⟨fun ⟨j,t,e⟩ => g e ▸ mem_filter.mp t,fun y => ⟨i,mem_filter.mpr y,rfl⟩⟩
  intro j u
  obtain ⟨i,_,t⟩ := (applyIds_mem (h c) q).mp u
  exact ⟨i,t⟩

theorem physical_records (h : ∀ c, Beam.Lists uid s c Z.dom (get a c)) :
    Records a (physical s uid Z) := by
  intro c i
  constructor
  · intro w
    obtain ⟨j,rfl⟩ := (h c).named i w
    obtain ⟨m,t⟩ := ((h c).covered _).mp w
    exact ⟨_,_,m,rfl,t,rfl⟩
  rintro ⟨_,j,p,rfl,t,rfl⟩
  exact ((h c).covered j).mpr ⟨p,t⟩

end NR15.Flag.Aux.Mix
