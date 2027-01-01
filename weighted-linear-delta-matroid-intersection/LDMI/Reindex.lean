import LDMI.Blocks
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Sum.Order

/-! Simultaneous reindexing and the elementary blocks in the projection
reduction. All regularity statements include the empty principal set. -/

open Finset
open scoped symmDiff
namespace LDMI

variable {K V U : Type*} [Field K] [DecidableEq V] [Fintype V]
  [DecidableEq U] [Fintype U] {A : Mat V K} {B : Mat U K} {s : Finset V}

omit [DecidableEq V] in
theorem reg_image {j : V → U} (hj : Function.Injective j)
    (eq : ∀ i ∈ s, ∀ k ∈ s, A i k = B (j i) (j k)) :
    Reg B (s.image j) ↔ Reg A s := by
  have mv_eq : ∀ (v : V → K) (w : U → K), Supp s v → Supp (s.image j) w →
      (∀ i ∈ s, w (j i) = v i) → ∀ i ∈ s, mv B w (j i) = mv A v i := by
    intro v w hv hw e i hi
    rw [mv_sum _ hw,mv_sum _ hv,sum_image hj.injOn]
    exact sum_congr rfl fun k hk => by rw [e k hk,eq i hi k hk]
  constructor
  · intro h v hv
    let w := Function.extend j v (fun _ => 0)
    have e : ∀ i, w (j i) = v i := hj.extend_apply v (fun _ => 0)
    have hw : Supp (s.image j) w := by
      intro i hi
      by_cases he : ∃ k, j k = i
      · obtain ⟨k,rfl⟩ := he
        rw [e]
        exact hv.1 k (fun hk => hi (mem_image_of_mem _ hk))
      · exact Function.extend_apply' v (fun _ => 0) i he
    have hn : Null B (s.image j) w := by
      refine ⟨hw, fun i hi => ?_⟩
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
      exact (mv_eq v w hv.1 hw (fun i _ => e i) k hk).trans (hv.2 k hk)
    exact fun i => (e i).symm.trans (h w hn _)
  · intro h w hw
    let v := fun i => w (j i)
    have hv : Supp s v := by
      intro i hi; apply hw.1
      rintro e
      obtain ⟨k,hk,hki⟩ := mem_image.mp e
      exact hi (hj hki ▸ hk)
    have hn : Null A s v :=
      ⟨hv, fun i hi => (mv_eq v w hv hw.1 (fun _ _ => rfl) i hi).symm.trans
        (hw.2 _ (mem_image_of_mem _ hi))⟩
    intro i
    by_cases hi : i ∈ s.image j
    · obtain ⟨k,_,rfl⟩ := mem_image.mp hi
      exact h v hn k
    · exact hw.1 i hi

def blocks (A : Mat V K) (B : Mat U K) : Mat (V ⊕ U) K
  | .inl i, .inl j => A i j
  | .inr i, .inr j => B i j
  | _, _ => 0

omit [DecidableEq V] [DecidableEq U] [Fintype V] [Fintype U] in
theorem Alt.blocks (a : Alt A) (b : Alt B) : Alt (LDMI.blocks A B) where
  diag i := by cases i <;> simp [LDMI.blocks,a.diag,b.diag]
  skew i j := by
    cases i <;> cases j
    · exact a.skew _ _
    · simp [LDMI.blocks]
    · simp [LDMI.blocks]
    · exact b.skew _ _

theorem reg_sum (a : Alt A) (b : Alt B) (s : Finset V) (t : Finset U) :
    Reg (blocks A B) (s.disjSum t) ↔ Reg A s ∧ Reg B t := by
  rw [show s.disjSum t = s.image Sum.inl ∪ t.image Sum.inr by ext; simp [mem_disjSum]]
  rw [reg_blocks (a.blocks b)]
  · exact and_congr (reg_image Sum.inl_injective fun _ _ _ _ => rfl)
      (reg_image Sum.inr_injective fun _ _ _ _ => rfl)
  · intro i hi j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hj
    rfl

def stair {D : Type*} [LinearOrder D] (key : V → D) : Mat V K :=
  fun i j => if key i < key j then 1 else if key j < key i then -1 else 0

omit [DecidableEq V] [Fintype V] in
theorem alt_stair {D : Type*} [LinearOrder D] (key : V → D) : Alt (stair (K := K) key) where
  diag i := by simp [stair]
  skew i j := by
    rcases lt_trichotomy (key i) (key j) with h|h|h
    · simp [stair,h,h.not_gt]
    · simp [stair,h]
    · simp [stair,h,h.not_gt]

/-- With the first two remaining indices as a pivot, both pivot columns
agree off the pivot. The correction on every remaining entry is zero. -/
theorem reg_stair {D : Type*} [LinearOrder D] {key : V → D}
    (inj : Function.Injective key) (s : Finset V) :
    Reg (stair (K := K) key) s ↔ s.card % 2 = 0 := by
  have a := alt_stair (K := K) key
  refine ⟨fun h => h.even a, ?_⟩
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hc
    by_cases he : s.Nonempty
    · obtain ⟨b,hb,hmin⟩ := exists_min_image s key he
      have hn : (s.erase b).Nonempty := by
        rw [← card_pos,card_erase_of_mem hb]
        have := card_pos.mpr he; omega
      obtain ⟨r,hr,rmin⟩ := exists_min_image _ key hn
      obtain ⟨hne,hr'⟩ := mem_erase.mp hr
      have lt (i) (hi : i ∈ s) (h : i ≠ b) : key b < key i :=
        (hmin i hi).lt_of_ne (inj.ne h.symm)
      have hp : Edge (stair (K := K) key) b r := by simp [Edge,stair,lt r hr' hne]
      have sub : ({b,r} : Finset V) ⊆ s := by grind
      have hcard : (s \ {b,r}).card % 2 = 0 := by
        rw [card_sdiff_of_subset sub,card_pair hne.symm]; omega
      have hrec := ih _ (sdiff_ssubset sub (by simp)) hcard
      have ho (i) (hi : i ∈ s \ {b,r}) :
          col (stair (K := K) key) r i = col (stair key) b i := by
        have e := lt i (mem_sdiff.mp hi).1 (by grind)
        have g := (rmin i (by grind)).lt_of_ne (inj.ne (by grind : r ≠ i))
        simp [col,basis,stair,e,g,e.not_gt,g.not_gt,(show i ≠ b by grind),
          (show i ≠ r by grind)]
      have hrp : Reg (pivot (stair (K := K) key) b r) (s \ {b,r}) := by
        apply hrec.congr
        intro i hi j hj
        simp [pivot,ho i hi,ho j hj]
      rw [(pivot_correct a hp).reg a (a.pivot ..),
          show {b,r} ∆ (s \ {b,r}) = s by ext; grind] at hrp
      exact hrp
    · simp [not_nonempty_iff_eq_empty.mp he]

end LDMI
