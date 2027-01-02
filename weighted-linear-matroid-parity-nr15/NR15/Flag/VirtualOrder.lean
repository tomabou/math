import NR15.Flag.VirtualBind
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit
open NR53.Branched NR53.Repair NR53.Repair.Actual NR53.Wedge NR53.Wedge.Spin
open NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Ledger
open NR53.Wedge.Spin.Deferred.Ledger.Columns NR15.Root.Weave
open Matrix Finset Skew Module
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n o k r t : ℕ} {b : Bool}
  {π π₁ p s : Fin n → ℤ} {ρ : Fin n → Fin n} {q : Fin n → ℕ}
  {α : Spin.Structure (Fin n)} {l : ℤ} {i j : Fin n}
  {c d : Upper (Fin n)} {κ : Archive F (Fin n)} {μ : Replace.Packet F}
  {Q : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)

open Queue
variable {V : Type} [Fintype V] [DecidableEq V]
  {Γ : V → Spin.Structure (Fin n)} {jv : V → Fin n} {door wt bot key : V → ℕ}
  {top : ℕ → ℕ} {time : V → ℤ} {g : V} {S : Finset V}
  {η : Archive F (Fin n)} {ν : Replace.Packet F}

namespace Queue

theorem start_mono (wt door : V → ℕ) : Monotone (start wt door) := by
  intro i j e
  apply Nat.add_le_add e
  apply sum_le_sum_of_subset
  intro a u
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp u).2.trans_le e⟩

theorem earlier (e : o < k) : post wt door o < start wt door k := by
  change post wt door o+1 ≤ _
  rw [← start_one]
  exact start_mono _ _ e

theorem growing (wt door : V → ℕ) : StrictMono (post wt door) := by
  intro i j v
  exact (earlier v).trans_le (Nat.le_add_right _ _)

theorem strict (e : 0 < wt g) :
    inset wt door key g < post wt door (door g) := by
  apply Nat.add_lt_add_left
  let t := univ.filter fun i => door i = door g ∧ key i < key g
  have no : g ∉ t := by simp [t]
  have y : insert g t ⊆ univ.filter fun i => door i = door g := by
    intro i a
    rcases mem_insert.mp a with rfl | q
    · simp
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp q).2.1⟩
  have v := sum_le_sum_of_subset (f:=wt) y
  rw [sum_insert no] at v
  change ∑ i ∈ t, wt i < _
  omega

theorem same {h : V} (e : door g = door h) (a : key g < key h) (b : 0 < wt g) :
    inset wt door key g < inset wt door key h := by
  rw [inset,inset,e]
  apply Nat.add_lt_add_left
  let t := univ.filter fun i => door i = door h ∧ key i < key g
  have no : g ∉ t := by simp [t]
  have y : insert g t ⊆ univ.filter fun i => door i = door h ∧ key i < key h := by
    intro i v
    rcases mem_insert.mp v with rfl|u
    · simp [e,a]
    have w := (mem_filter.mp u).2
    exact mem_filter.mpr ⟨mem_univ _,w.1,w.2.trans a⟩
  have v := sum_le_sum_of_subset (f:=wt) y
  rw [sum_insert no] at v
  change ∑ i ∈ t, wt i < _
  omega

theorem previous (e : door g ≤ k) (a : 0 < wt g) :
    inset wt door key g < post wt door k :=
  (strict a).trans_le ((growing _ _).monotone e)

theorem later (e : k < door g) : post wt door k < inset wt door key g :=
  (earlier e).trans_le (Nat.le_add_right _ _)

theorem split_slots (a : 0 < wt g) : post wt door k ≠ inset wt door key g := by
  rcases lt_or_ge k (door g) with h|h
  · exact (later h).ne
  exact (previous h a).ne'

theorem unique {h : V} (d : Function.Injective key) (ag : 0 < wt g) (ah : 0 < wt h)
    (e : inset wt door key g = inset wt door key h) : g = h := by
  rcases lt_trichotomy (door g) (door h) with t|t|t
  · exact ((strict ag).trans (later t)).ne e |>.elim
  · rcases lt_trichotomy (key g) (key h) with q|q|q
    · exact (same t q ag).ne e |>.elim
    · exact d q
    exact (same t.symm q ah).ne e.symm |>.elim
  exact ((strict ah).trans (later t)).ne e.symm |>.elim

theorem before_post (wt door : V → ℕ) (k : ℕ) :
    post wt door k = k + ∑ g with door g ≤ k, wt g := by
  have h := start_one wt door k
  unfold start at h
  simp only [Nat.lt_succ_iff] at h
  omega

theorem size (h : ∀ g, door g ≤ k) :
    post (bead q jv) door k = k + #(univ.filter fun g => 0 < bead q jv g) := by
  rw [before_post]
  have e : univ.filter (fun g => door g ≤ k) = univ := by ext g; simp [h g]
  have w (S : Finset V) : #S = ∑ _i ∈ S, 1 := by simp
  rw [e,w,sum_filter]
  apply congrArg (k+·)
  apply sum_congr rfl
  intro i _
  unfold bead
  split <;> simp

theorem cover (d : Function.Injective key) (h : ∀ g, door g ≤ k) :
    (range k).image (post (bead q jv) door) ∪
      (univ.filter (fun g => 0 < bead q jv g)).image (inset (bead q jv) door key) =
        range (post (bead q jv) door k) := by
  apply eq_of_subset_of_card_le
  · intro i a
    apply mem_range.mpr
    rcases mem_union.mp a with v|v
    · obtain ⟨u,b,rfl⟩ := mem_image.mp v
      exact growing _ _ (mem_range.mp b)
    obtain ⟨g,b,rfl⟩ := mem_image.mp v
    exact previous (h g) (mem_filter.mp b).2
  have y : Set.InjOn (inset (bead q jv) door key)
      ↑(univ.filter fun g => 0 < bead q jv g) :=
    fun _ a _ b e => unique d (mem_filter.mp a).2 (mem_filter.mp b).2 e
  rw [card_range,card_union_of_disjoint,card_image_of_injective _ (growing _ _).injective,
    card_image_of_injOn y,card_range,size h]
  apply disjoint_left.mpr
  intro i a b
  obtain ⟨k,_,rfl⟩ := mem_image.mp a
  obtain ⟨g,w,e⟩ := mem_image.mp b
  exact split_slots (mem_filter.mp w).2 e.symm

end Queue

end NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit

