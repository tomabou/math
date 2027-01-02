import NR15.Root.MdDecide
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Rank
open NR53 NR53.Nested NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred.Ledger
open NR53.Wedge.Spin.Deferred.Ledger.Masks
open NR53.Phys NR53.Repair NR53.Repair.Actual NR53.Postorder
open Matrix Finset NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b a M t u k q r : ℕ} {A : Assay F} {c : Duo F}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ} {D : ℕ}
  {N₀ H₀ M₀ D₀ d₀ : ι → ℕ} {e : Fin n ↪ Fin d}


open Branched Branched.Reduce Palette Pack Split Split.Pages Split.Pages.LocalPath
open Contacts.Remap.Runs NR15.Root.Slice
variable [NeZero n] {κ : Replace.Packet F} {lit : Mem Bool} {f w : Ids} {i j : Fin n}

def stack (s : Pack.Strip) (i : ℕ) :=
  (range s.count).filter fun k => s.mask k i = true ∧ s.boundary k = true

def tier (κ : Replace.Packet F) (lit : Mem Bool) (f w : Ids) :=
  striped (archiveJob κ) lit f w

def many (n : ℕ) (κ : Replace.Packet F) (lit : Mem Bool) (j k : ℕ) :=
  j < #(Bands.rows (Bands.colors n lit) (Old.area n κ k))

structure Watched (n : ℕ) (κ : Replace.Packet F) (lit : Mem Bool) (f w : Ids) (N H b M : ℕ) : Prop where
  size : κ.2.1.1 = n
  positive : 0 < N
  compact : Bands.Compact n lit κ
  layers : Layers (tier κ lit f w) n lit
  limit : ∃ j t, t+4*j ≤ M*M+4*b ∧
    Depth n κ (many n κ lit j) t
  solo : ∀ i : Fin n, ∀ k < κ.1, i ∈ Old.area n κ k → pinSet f k = true →
    ∀ l < κ.1, i ∈ Old.area n κ l → pinSet f l = true → k = l
  seen : ∀ j, ∀ k < κ.1, #(Bands.rows (Bands.colors n lit) (Old.area n κ k)) ≤ j →
    #(univ.filter fun i : Fin n => i ∈ Old.area n κ k ∧ ∃ t < w.1, w.2 t = i.val) ≤ 2*j+2


theorem limited {D : Postorder.Split.Table}
    (s : Relaxed n κ (Bands.colors n lit) D (heavy n κ lit (sort N H b)) (M*M)) (p : 0 < N) :
    ∃ j t, t+4*j ≤ M*M+4*b ∧
      Depth n κ (many n κ lit j) t := by
  rcases s with s | ⟨s,_⟩
  · refine ⟨b,M*M,le_rfl,?_⟩
    exact s.mono fun k _ u => of_not_not fun w => not_le_of_gt u (Needles.light_rows w p)
  refine ⟨Fintype.card {i // Bands.colors n lit i = true},0,by omega,fun i => ?_⟩
  rw [Nat.le_zero, Finset.card_eq_zero]
  refine eq_empty_iff_forall_notMem.mpr ?_
  intro k w
  have g : Fintype.card {i // Bands.colors n lit i = true} < #(Bands.rows (Bands.colors n lit) (Old.area n κ k)) := (mem_filter.mp w).2.1
  apply g.not_ge
  rw [Fintype.card_subtype]
  exact card_le_card (fun _ e => mem_filter.mpr ⟨mem_univ _,(Bands.in_rows.mp e).2⟩)

namespace Watched
variable (v : Watched n κ lit f w N H b M) (i : Fin n)
include v

theorem ends (κ₀ : ℕ) :
    #((range κ.1).filter fun k => i ∈ Old.area n κ k ∧ edgeBits lit (archiveJob κ) k = true ∧
      #(Bands.rows (Bands.colors n lit) (Old.area n κ k)) ≤ κ₀) ≤ (κ₀+1)*2 := by
  obtain rfl := v.size
  let x := archiveJob κ
  apply le_trans _ (short_count (x:=x) v.compact i κ₀)
  apply le_trans _ (card_image_le (s:=shortEnds lit x i κ₀) (f:=(stops lit x).2))
  apply card_le_card
  intro k h
  obtain ⟨e,t,y,z⟩ := mem_filter.mp h
  obtain ⟨p,a,q⟩ := (enumerate_spec (edgeBits lit x) x.count).all k (mem_range.mp e) y
  change (stops lit x).2 p = k at q
  exact mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_range.mpr a,by rw [q];exact ⟨t,z⟩⟩,q⟩

theorem fences_on :
    #((range κ.1).filter fun k => i ∈ Old.area n κ k ∧ pinSet f k = true) ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro k h l g
  exact v.solo i k (mem_range.mp (mem_filter.mp h).1) (mem_filter.mp h).2.1 (mem_filter.mp h).2.2
    l (mem_range.mp (mem_filter.mp g).1) (mem_filter.mp g).2.1 (mem_filter.mp g).2.2

theorem fences_before :
    #((range κ.1).filter fun k => i ∈ Old.area n κ k ∧
      edgeBits lit (archiveJob κ) k = false ∧ pinSet f (k+1) = true) ≤ 1 := by
  apply le_trans _ (v.fences_on i)
  apply card_le_card_of_injOn Nat.succ
  · intro k h
    obtain ⟨a,j,r,q⟩ := mem_filter.mp h
    have e := Bool.eq_false_iff.mp r
    have d := mt (edge_test (x:=archiveJob κ) (lit:=lit) (mem_range.mp a)).mpr e
    have y : k+1 < κ.1 := by by_contra! z;exact d (by intro t;exact (z.not_gt t).elim)
    have t := of_not_not fun z => d (fun _ => z)
    refine mem_filter.mpr ⟨mem_range.mpr y,?_,q⟩
    obtain rfl := v.size
    exact (v.compact.same y (Nat.le_succ k) t).1 j
  exact fun _ _ _ _ z => Nat.succ.inj z

theorem entries (κ₀ : ℕ) :
    #((range κ.1).filter fun k => i ∈ Old.area n κ k ∧
      #(Bands.rows (Bands.colors n lit) (Old.area n κ k)) ≤ κ₀ ∧
      (tier κ lit f w).endBit k = false ∧ (tier κ lit f w).boundary k = true) ≤ 2*κ₀+3 := by
  let s := tier κ lit f w
  let A := (Finset.range κ.1).filter fun k => i ∈ Old.area n κ k ∧
      #(Bands.rows (Bands.colors n lit) (Old.area n κ k)) ≤ κ₀ ∧
      s.endBit k = false ∧ s.boundary k = true
  change #A ≤ _
  by_cases p : A.Nonempty
  · let l := A.max' p
    obtain ⟨a,c,y,_⟩ := mem_filter.mp (show l ∈ A from A.max'_mem p)
    apply le_trans (card_le_card (show A ⊆ insert l (A.erase l) from fun j r =>
      mem_insert.mpr (or_iff_not_imp_left.mpr fun y => mem_erase.mpr ⟨y,r⟩)))
    apply (card_insert_le ..).trans
    apply Nat.succ_le_succ
    apply le_trans _ (v.seen κ₀ l (mem_range.mp a) y)
    have hh (k : ↥(A.erase l)) : s.endBit k = false ∧ k+1 < s.count ∧
        ∃ t < s.watch.1, s.entry k t = false ∧ s.entry (k+1) t = true := by
      obtain ⟨u,_,_,d,e⟩ := mem_filter.mp (mem_erase.mp k.property).2
      exact ⟨d,v.layers.new_mark (mem_range.mp u) d e⟩
    choose t h r using fun k => (hh k).2.2
    let z (k : ↥(A.erase l)) : Fin n := ⟨s.watch.2 (t k),v.layers.valid _ (h k)⟩
    rw [← card_attach]
    apply card_le_card_of_injOn z
    · intro k _
      obtain ⟨e,g⟩ := mem_erase.mp k.property
      have q : k.val < l := lt_of_le_of_ne (A.le_max' _ g) e
      have d := v.layers.grow _ (hh k).2.1 (hh k).1 _ i.isLt (mem_filter.mp g).2.1
      exact mem_filter.mpr ⟨mem_univ _,v.layers.nest _ _ q (mem_range.mp a) _ i.isLt d c
        _ (z k).isLt (r k).2,t k,h k,rfl⟩
    intro k _ m _ y
    have u : s.watch.2 (t k) = s.watch.2 (t m) := congrArg Fin.val y
    have g := r k
    change s.mask k (s.watch.2 (t k)) = false ∧ s.mask (k+1) (s.watch.2 (t k)) = true at g
    rw [u] at g
    exact Subtype.ext (le_antisymm
      (v.layers.separated _ (z m).isLt (hh k).2.1 (hh m).2.1 (hh k).1 (hh m).1 g (r m))
      (v.layers.separated _ (z m).isLt (hh m).2.1 (hh k).2.1 (hh m).1 (hh k).1 (r m) g))
  rw [not_nonempty_iff_eq_empty.mp p,card_empty];omega

theorem total : #(stack (tier κ lit f w) i.val) ≤ M*M+4*b+7 := by
  obtain ⟨κ₀,t,pay,dep⟩ := v.limit
  have y := card_union_le _ _ |>.trans (add_le_add
    (card_union_le _ _ |>.trans (add_le_add (dep i) (v.ends i κ₀)))
    (card_union_le _ _ |>.trans (add_le_add (v.entries i κ₀)
      (card_union_le _ _ |>.trans (add_le_add (v.fences_on i) (v.fences_before i))))))
  refine le_trans (card_le_card ?_) (y.trans (by omega))
  intro k a
  obtain ⟨e,d,j⟩ := mem_filter.mp a
  change k ∈ Finset.range κ.1 at e
  change i ∈ Old.area n κ k at d
  by_cases q : κ₀ < #(Bands.rows (Bands.colors n lit) (Old.area n κ k))
  · apply mem_union_left
    apply mem_union_left
    apply mem_filter.mpr
    exact ⟨e,q,d⟩
  have g := le_of_not_gt q
  by_cases u : edgeBits lit (archiveJob κ) k = true
  · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨e,d,u,g⟩))
  apply mem_union_right
  by_cases l : (tier κ lit f w).endBit k = false
  · exact mem_union_left _ (mem_filter.mpr ⟨e,d,g,l,j⟩)
  apply mem_union_right
  change ¬fences κ.1 (edgeBits lit (archiveJob κ)) f k = false at l
  simp only [fences,tab_in _ _ (mem_range.mp e),Bool.eq_false_iff.mp (Bool.eq_false_iff.mpr u),
    Bool.eq_false_iff.mpr u,Bool.false_or,Bool.or_eq_false_iff,not_and] at l
  by_cases s : pinSet f k = true
  · exact mem_union_left _ (mem_filter.mpr ⟨e,d,s⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨e,d,Bool.eq_false_iff.mpr u,
    Bool.eq_true_of_not_eq_false (l (Bool.eq_false_iff.mpr s))⟩)

end Watched

end NR15.Root.Rank
