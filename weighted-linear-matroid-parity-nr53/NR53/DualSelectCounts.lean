import NR53.GateRankCut
import NR53.OrderPanelProof

/-! Count all live leaves in an arbitrary dyadic interval from the two side trees. The virtual sum of the trees is never materialized. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.OrderTree.Log
open Finset
variable {H h n j a u k r c b : ℕ} {S U : Finset ℕ}
  {A B E K : Finset (Fin n)} {x y i : Fin n} {ρ τ : Fin n → ℕ} {σ : Fin n → Bool}
  {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}
variable {t t' : Book} {d₀ : Edit} {q : Anchor} {bit : Bool}
open PriorityTree
variable {M : Board} {N T a₀ b₀ : ℕ} {b₁ : Bool} {K₁ : Finset (Fin n)}
open Phys.Uncut.Timeline.Track (pointAt point_mem)
variable {h₀ i₀ j₀ : X → ℕ} {t₀ : X → Book}

def combined (t : Book) : Board := fun h j =>
  (((0,0),0),0,size (t.1.1.2.1 h j) + size (t.1.1.2.2.1 h j),0)

theorem Shows.size_side (d : Shows H S t σ A ρ) (l : h ≤ H)
    (m : Keeps H t.1.1.1 (subsetAt t A σ bit) M) :
    size (M h j) = #((A.filter (fun i => idx (key t i) h = j)).filter fun i => σ i = bit) := by
  have a : Registers H ((subsetAt t A σ bit).image t.1.1.1.2.1) M := m
  have y : (subsetAt t A σ bit).image t.1.1.1.2.1 =
      (A.filter fun i => σ i = bit).image (key t) := by rw [subsetAt,image_image];rfl
  rw [a.counts h l,y,block,filter_image,card_image_of_injOn]
  · congr 1
    ext i; simp only [mem_filter];tauto
  exact d.distinct.mono ((filter_subset ..).trans (filter_subset ..))

theorem Shows.combined_counts (d : Shows H S t σ A ρ) :
    Counts H (A.image (key t)) (combined t) := by
  intro h l j
  change size (t.1.1.2.1 h j) + size (t.1.1.2.2.1 h j) = _
  rw [d.size_side l d.view.leftIndex,d.size_side l d.view.rightIndex,
    block,filter_image,card_image_of_injOn (d.distinct.mono (filter_subset ..))]
  simpa using card_filter_add_card_filter_not (s:=A.filter (fun i => idx (key t i) h = j))
    (p:=fun i => σ i = true)

theorem Shows.combined_top (d : Shows H S t σ A ρ) :
    block (A.image (key t)) H 0 = A.image (key t) := by
  ext j
  rw [mem_block]
  refine and_iff_left_of_imp fun q => ?_
  obtain ⟨i,l,rfl⟩ := mem_image.mp q
  exact above_root (d.cut_here l).1 le_rfl

/-! Constant-time membership without clearing stale handles. Require the handle to be allocated, have the right name, and occupy a live leaf. -/
def member (t : Book) (i : ℕ) :=
  let u := t.2.1 i
  decide (u < t.1.2) && decide (t.2.2 u = i) && decide (0 < size (combined t 0 (address t i)))

theorem Shows.member_iff (d : Shows H S t σ A ρ) (i : Fin n) :
    member t i.val = true ↔ i ∈ A := by
  change (decide (handle t i < t.1.2) && decide (t.2.2 (handle t i) = i.val) &&
    decide (0 < size (combined t 0 (key t i)))) = true ↔ _
  simp only [Bool.and_eq_true,decide_eq_true_eq,d.combined_counts 0 (Nat.zero_le _),card_pos]
  constructor
  · rintro ⟨⟨l,y⟩,m,w⟩
    obtain ⟨a,z⟩ := mem_block.mp w
    rw [idx_zero] at z
    subst m
    obtain ⟨j,h,e⟩ := mem_image.mp a
    have p : handle t j = handle t i := d.view.file.links.qinj (d.valid _ h) (mem_range.mpr l) e
    have q : j = i := Fin.ext ((d.name j h).symm.trans ((congrArg _ p).trans y))
    exact q ▸ h
  intro h
  exact ⟨⟨mem_range.mp (d.valid i h),d.name i h⟩,_,mem_block.mpr
    ⟨mem_image_of_mem _ h,idx_zero _⟩⟩

theorem fixed_total (t : Fixed F t₀) (h : Fixed F h₀) (i : Fixed F i₀) :
    Fixed F (fun x => size (combined (t₀ x) (h₀ x) (i₀ x))) := by
  have r := t.fst.fst.snd
  exact (((r.fst.get h).get i).snd.snd.fst).inc (((r.snd.fst.get h).get i).snd.snd.fst)

theorem fixed_member (t : Fixed F t₀) (i : Fixed F i₀) :
    Fixed F (fun x => member (t₀ x) (i₀ x)) := by
  let u := t.snd.fst.get i
  let m := fixed_total t (.num 0) (fixed_address t i)
  exact ((u.lt t.fst.snd).both ((t.snd.snd.get u).eq i)).both ((Fixed.num 0).lt m)

end NR53.OrderTree.Log
