import NR53.FileTreeCompare
import NR53.FileTreeBalance

/-! Ordered handles with three independent counted subsets, for live rows, live columns and marked cuts. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.OrderTree
open Finset
variable {S T U V : Finset ℕ} {a b c f g h i j k m n r s t u v w x y z H : ℕ}
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}
open PriorityTree
variable {B : Board} {A : Mem ℕ} {T₀ : I → ℝ}
  {e₀ : I → X} {h₀ i₀ a₀ j₀ r₀ : X → ℕ} {B₀ : X → Board}
open Phys.Uncut.Timeline.Track (pointAt point_mem point_present point_strict point_image)
variable {P : Plan} {p₀ : X → Plan}
variable {M C : Board} {v₀ : X → Bool} {bit : Bool}
variable {f₁ : X → Mem ℕ} {p₁ : I → Plan} {M₁ : I → Board} {b₁ : I → Bool}
  {u₁ j₁ : I → ℕ} {Q₁ R₁ : I → Mem ℕ}
variable {D E W : Finset ℕ}

section

abbrev Panel := File × Board × Board × Board
abbrev Bits := Bool × Bool × Bool
def start : Panel := (blankFile,clear,clear,clear)

structure Holds (H : ℕ) (D S L R K : Finset ℕ) (G : Panel) : Prop where
  file : Stored H D S G.1
  left : L ⊆ D
  right : R ⊆ D
  keys : K ⊆ D
  leftIndex : Keeps H G.1 L G.2.1
  rightIndex : Keeps H G.1 R G.2.2.1
  keyIndex : Keeps H G.1 K G.2.2.2

def plusOne (S : Finset ℕ) (u : ℕ) (b : Bool) := if b then insert u S else S
def enlarge (P : Plan) (G : Panel) (u : ℕ) (b : Bits) : Panel :=
  (record P G.1 u,transport P G.2.1 b.1,transport P G.2.2.1 b.2.1,transport P G.2.2.2 b.2.2)
def insertAt (H : ℕ) (G : Panel) (a u : ℕ) (b : Bits) :=
  enlarge (plan G.1.1 H a) G u b

theorem Holds.start (H : ℕ) : Holds H ∅ ∅ ∅ ∅ ∅ OrderTree.start :=
  ⟨Stored.start _,Subset.refl _,Subset.refl _,Subset.refl _,
    Keeps.empty ..,Keeps.empty ..,Keeps.empty ..⟩

theorem plusOne_sub (q : E ⊆ D) (u : ℕ) (bit : Bool) :
    plusOne E u bit ⊆ insert u D := by
  cases bit
  · exact q.trans (subset_insert ..)
  exact insert_subset (mem_insert_self ..) (q.trans (subset_insert ..))

variable {G : Panel} {L R K : Finset ℕ}
theorem Holds.grow (q : Holds H D S L R K G) (p : P.Valid H S a h)
    (l : u ∉ D) (b : Bits) :
    Holds H (insert u D) (refile S a h)
        (plusOne L u b.1) (plusOne R u b.2.1) (plusOne K u b.2.2)
        (enlarge P G u b) :=
  ⟨q.file.next p l,plusOne_sub q.left ..,plusOne_sub q.right ..,plusOne_sub q.keys ..,
    q.file.carry p l q.left q.leftIndex _,q.file.carry p l q.right q.rightIndex _,
    q.file.carry p l q.keys q.keyIndex _⟩

end

/-! A postcondition including permanent names, comparison laws, counts and amortized cost. -/
section
variable {G : Panel} {L R K : Finset ℕ}

def loc (G : Panel) := G.1.2.1
def effort (H : ℕ) (G : Panel) (a : ℕ) := volume H (plan G.1.1 H a)

structure Extends (D : Finset ℕ) (G G' : Panel) (a u : ℕ) : Prop where
  old : ∀ i ∈ D, ∀ j ∈ D, loc G' i < loc G' j ↔ loc G i < loc G j
  cut : ∀ i ∈ D, loc G' i < loc G' u ↔ loc G i < a

theorem Holds.insert (q : Holds H D S L R K G) (w : #D < limit H) (z : a < 2^H)
    (l : u ∉ D) (b : Bits) :
    ∃ U, Holds H (insert u D) U (plusOne L u b.1) (plusOne R u b.2.1)
      (plusOne K u b.2.2) (insertAt H G a u b) ∧
      Extends D G (insertAt H G a u b) a u ∧
      effort H G a + prepay H U ≤ perInsert H + prepay H S := by
  have p := q.file.schedule w z
  exact ⟨_,q.grow p l b,
    ⟨fun _ r _ t => q.file.compare p l r t,fun _ r => q.file.boundary p l r⟩,p.volume_le⟩

end

/-! Count the live handles of any one subset before a cut, or read its total at the root. -/
section
variable {C₀ : File} {G : Panel} {L R K : Finset ℕ}

section

def priorTo (E : Finset ℕ) (C₀ : File) (a : ℕ) :=
  #(E.filter fun i => C₀.2.1 i < a)
def population (H : ℕ) (B : Board) := size (B H 0)
def handleAt (H : ℕ) (C₀ : File) (B : Board) (j : ℕ) :=
  C₀.2.2 (selectAt B H 0 j)

variable (s₀ : Stored H D S C₀) (z₀ : E ⊆ D) (m₀ : Keeps H C₀ E M)
include s₀ z₀
theorem Stored.total_block : block (E.image C₀.2.1) H 0 = E.image C₀.2.1 := by
  ext i
  rw [mem_block]
  refine and_iff_left_of_imp fun t => ?_
  obtain ⟨j,u,rfl⟩ := mem_image.mp t
  exact above_root (s₀.small (z₀ u)) le_rfl

theorem Stored.before_eq (a : ℕ) : before (E.image C₀.2.1) a = priorTo E C₀ a := by
  rw [before,priorTo,filter_image,card_image_of_injOn]
  exact s₀.links.qinj.mono ((filter_subset ..).trans z₀)

include m₀
theorem Stored.total : population H M = #E := by
  have c : Registers H (E.image C₀.2.1) M := m₀
  rw [population,c.counts H le_rfl,s₀.total_block z₀,
    card_image_of_injOn (s₀.links.qinj.mono z₀)]

theorem Stored.before (t : a < 2^H) : prefixAt M H a = priorTo E C₀ a := by
  have c : Registers H (E.image C₀.2.1) M := m₀
  rw [c.counts.prefix a le_rfl,above_root t le_rfl,s₀.total_block z₀,s₀.before_eq z₀]

end

/-! The counted selector returns the permanent handle, with its ordinal among exactly the specified subset. -/
section
variable (s₀ : Stored H D S C₀) (z₀ : E ⊆ D) (m₀ : Keeps H C₀ E M)

include s₀ z₀ m₀

theorem Stored.select (l : j < #E) :
    handleAt H C₀ M j ∈ E ∧ priorTo E C₀ (C₀.2.1 (handleAt H C₀ M j)) = j := by
  have c : Registers H (E.image C₀.2.1) M := m₀
  have y : j < #(block (E.image C₀.2.1) H 0) := by
    rwa [s₀.total_block z₀,card_image_of_injOn (s₀.links.qinj.mono z₀)]
  rw [handleAt,c.counts.select le_rfl y]
  have r := point_mem 0 y
  have w := before_at 0 y
  rw [s₀.total_block z₀] at r w ⊢
  obtain ⟨i,q,t⟩ := mem_image.mp r
  rw [← t,(s₀.links.forward i (z₀ q)).2,← s₀.before_eq z₀]
  rw [← t] at w
  exact ⟨q,w⟩

theorem Stored.handle (l : i ∈ E) :
    priorTo E C₀ (C₀.2.1 i) < #E ∧
      handleAt H C₀ M (priorTo E C₀ (C₀.2.1 i)) = i := by
  have z := mem_image_of_mem C₀.2.1 l
  have u := before_lt z
  rw [s₀.before_eq z₀,card_image_of_injOn (s₀.links.qinj.mono z₀)] at u
  obtain ⟨v,t⟩ := s₀.select z₀ m₀ u
  have t' := (s₀.before_eq z₀ _).trans (t.trans (s₀.before_eq z₀ _).symm)
  exact ⟨u,s₀.links.qinj (z₀ v) (z₀ l) (before_unique (mem_image_of_mem _ v) z t')⟩

end

end

end NR53.OrderTree
