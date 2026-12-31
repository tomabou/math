import Rank2.Large.Column
import Mathlib.Data.Fintype.Pi

/-! Families of disjoint independent sets, with primal and dual numerical
certificates. The maximum is used in the analysis, never computed. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Large

open Finset
variable {E : Type} [DecidableEq E] {G : Ground E}
  {S T A B : Finset E} {n η : ℕ} {I J : Fin n → Finset E}

theorem Ground.select (G : Ground E) (S : Finset E) :
    ∃ T ⊆ S, G.Good T ∧ T.card = G.r S := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | @insert x S hx ih =>
    obtain ⟨T,hT,gT,eq⟩ := ih
    by_cases h : G.r (insert x S) ≤ G.r S
    · exact ⟨T,hT.trans (subset_insert _ _),gT,
        eq.trans (h.antisymm (G.mono (subset_insert ..))).symm⟩
    have hn : x ∉ T := fun h => hx (hT h)
    have hu : insert x T ∪ S = insert x S := by rw [insert_union,union_eq_right.mpr hT]
    have hi : insert x T ∩ S = T := by
      ext y
      by_cases he : y = x
      · simp [he,hn,hx]
      · simp only [mem_inter,mem_insert,he,false_or,and_iff_left_iff_imp]
        exact fun ht => hT ht
    have hmod := G.submod (insert x T) S
    rw [hu,hi,gT] at hmod
    have hc := G.size (insert x T)
    rw [card_insert_of_notMem hn] at hc
    refine ⟨insert x T, insert_subset_insert x hT,?_,?_⟩
    · unfold Ground.Good; rw [card_insert_of_notMem hn]; omega
    · rw [card_insert_of_notMem hn]; omega

def total (I : Fin n → Finset E) := ∑ i, (I i).card

def used (I : Fin n → Finset E) := univ.biUnion I

def cut (G : Ground E) (S : Finset E) (n : ℕ) (T : Finset E) :=
  (S \ T).card + n * G.r T

structure Pack (G : Ground E) (S : Finset E) (I : Fin n → Finset E) : Prop where
  sub : ∀ i, I i ⊆ S
  dis : ∀ {i j}, i ≠ j → Disjoint (I i) (I j)
  good : ∀ i, G.Good (I i)

@[simp] theorem mem_used {x : E} : x ∈ used I ↔ ∃ i, x ∈ I i := by simp [used]

namespace Pack

theorem nil (G : Ground E) (S : Finset E) (n : ℕ) :
    Pack G S (fun _ : Fin n => ∅) := by
  constructor <;> simp

theorem used_eq (h : Pack G S I) : (used I).card = total I :=
  card_biUnion (fun _ _ _ _ hij => h.dis hij)

theorem used_sub (h : Pack G S I) : used I ⊆ S :=
  biUnion_subset_iff_forall_subset.mpr fun i _ => h.sub i

theorem size (h : Pack G S I) : total I ≤ S.card := h.used_eq.ge.trans (card_le_card h.used_sub)

theorem mono (h : Pack G S I) (hst : S ⊆ T) : Pack G T I :=
  ⟨fun i => (h.sub i).trans hst,h.dis,h.good⟩

theorem trim (h : Pack G S I) (hsub : ∀ i, J i ⊆ I i) (ht : ∀ i, J i ⊆ T) : Pack G T J :=
  ⟨ht,fun {i j} hn => (h.dis hn).mono (hsub i) (hsub j),fun i => (h.good i).sub (hsub i)⟩

theorem inside (h : Pack G S I) (T : Finset E) : Pack G T (fun i => I i ∩ T) :=
  h.trim (fun _ => inter_subset_left) (fun _ => inter_subset_right)

theorem outside (h : Pack G S I) (T : Finset E) : Pack G (S \ T) (fun i => I i \ T) :=
  h.trim (fun _ => sdiff_subset) (fun i _ hx =>
    mem_sdiff.mpr ⟨h.sub i (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩)

theorem inside_size (h : Pack G S I) (T : Finset E) :
    total (fun i => I i ∩ T) ≤ n * G.r T := by
  calc
    _ ≤ ∑ _ : Fin n, G.r T := sum_le_sum fun i _ =>
      ((h.inside T).good i).ge.trans (G.mono inter_subset_right)
    _ = _ := by simp

theorem weak (h : Pack G S I) (T : Finset E) : total I ≤ cut G S n T := by
  have hc : total (fun i => I i \ T) + total (fun i => I i ∩ T) = total I := by
    rw [total,total,← sum_add_distrib]
    exact sum_congr rfl fun i _ => card_sdiff_add_card_inter _ _
  exact hc.ge.trans (Nat.add_le_add (h.outside T).size (h.inside_size T))

theorem cover (h : Pack G S I) (T : Finset E) (ht : S \ T ⊆ used I) :
    (S \ T).card + total (fun i => I i ∩ T) = total I := by
  have he : S \ T = used I \ T := by
    ext x
    simp only [mem_sdiff]
    exact ⟨fun hx => ⟨ht (mem_sdiff.mpr hx),hx.2⟩,fun hx => ⟨h.used_sub hx.1,hx.2⟩⟩
  rw [he, ← (h.inside T).used_eq,← h.used_eq]
  have hi : used (fun i => I i ∩ T) = used I ∩ T := (biUnion_inter ..).symm
  rw [hi, card_sdiff_add_card_inter]

theorem contract (h : Pack G S I) (A : Finset E) :
    ∃ J : Fin n → Finset E, Pack (G.contract A) (S \ A) J ∧
      (∀ i, J i ⊆ I i \ A) ∧ total I ≤ n*G.r A + total J := by
  choose J hj gj ej using fun i => (G.contract A).select (I i \ A)
  refine ⟨J,⟨fun i => (hj i).trans ((h.outside A).sub i),
    fun {i j} hn => ((h.outside A).dis hn).mono (hj i) (hj j),gj⟩,hj,?_⟩
  calc
    _ ≤ ∑ i, (G.r A + (J i).card) := sum_le_sum fun i _ => by
      rw [ej i]
      exact (h.good i).contract_cut
    _ = _ := by simp [sum_add_distrib,total]

end Pack

variable [Fintype E]

open scoped Classical in
def cap (G : Ground E) (S : Finset E) (n : ℕ) :=
  (univ.filter (fun I : Fin n → Finset E => Pack G S I)).sup total

theorem Pack.le_cap (h : Pack G S I) : total I ≤ cap G S n := by
  classical
  exact le_sup (f := total) (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem cap_witness (G : Ground E) (S : Finset E) (n : ℕ) :
    ∃ I : Fin n → Finset E, Pack G S I ∧ cap G S n = total I := by
  classical
  obtain ⟨I,hI,e⟩ := exists_mem_eq_sup (univ.filter (fun I : Fin n → Finset E => Pack G S I))
    ⟨_,mem_filter.mpr ⟨mem_univ _,Pack.nil G S n⟩⟩ total
  exact ⟨I,(mem_filter.mp hI).2,e⟩

theorem cap_le_cut (G : Ground E) (S : Finset E) (n : ℕ) (T : Finset E) :
    cap G S n ≤ cut G S n T := by
  obtain ⟨I,h,e⟩ := cap_witness G S n
  exact e.le.trans (h.weak T)

theorem cap_size (G : Ground E) (S : Finset E) (n : ℕ) : cap G S n ≤ S.card := by
  obtain ⟨I,h,e⟩ := cap_witness G S n
  exact e.le.trans h.size

theorem cap_split (G : Ground E) (S A B : Finset E) (n : ℕ) :
    cap G S n ≤ (S \ B).card + n * G.r A + cap (G.contract A) (B \ A) n := by
  obtain ⟨I,h,e⟩ := cap_witness G S n
  obtain ⟨J,hj,_,hJ⟩ := (h.inside B).contract A
  have hle := hj.le_cap
  have h₁ := (h.outside B).size
  have h₂ : total (fun i => I i \ B) + total (fun i => I i ∩ B) = total I := by
    rw [total,total,← sum_add_distrib]
    exact sum_congr rfl fun i _ => card_sdiff_add_card_inter _ _
  omega

omit [Fintype E] in
structure Near (G : Ground E) (S : Finset E) (η : ℕ)
    (I : Fin n → Finset E) (T : Finset E) : Prop where
  feasible : Pack G S I
  subset : T ⊆ S
  gap : cut G S n T ≤ total I + η

theorem Near.primal (h : Near G S η I T) : cap G S n ≤ total I + η :=
  (cap_le_cut G S n T).trans h.gap

omit [Fintype E] in
theorem Near.dual (h : Near G S η I T) (A : Finset E) : cut G S n T ≤ cut G S n A + η :=
  h.gap.trans (Nat.add_le_add_right (h.feasible.weak _) _)

end Rank2.Large

