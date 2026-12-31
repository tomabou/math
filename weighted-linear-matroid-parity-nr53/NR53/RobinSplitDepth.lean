import NR53.WideLabSurveyOpen
import NR53.RobinTraceEnds
import NR53.PageBound
import NR53.InitLabPeriodTall
import NR53.WideLabShortCompute

/-! Inside one zone the signed count of changed axes is a difference of two signs. Thus the number of changed columns is at most the number of rows plus two. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Postorder.Split.Pages.LocalPath
open Finset Phys Phys.Bands Phys.Reader Matrix Module Skew Skew.Hubs Front Wedge Wedge.Spin Wedge.Spin.Fold

section
open Branched Branched.Reduce
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n H D k p q a b : ℕ}
  {γ : Fin n → Bool} {lit : Mem Bool} {i : Fin n}
  {t : Replace.Packet F} {vs : List (Slip F (Fin n))} {x : Job F}

section
variable {j : Fin x.width} {U : List (Fin x.width)}
  {w : Plan} {d : Table} {l : ℕ}

theorem sign_count (γ : Fin n → Bool) (Z : List (Fin n)) :
    weight (Branched.signs γ) Z = 2*((Z.filter γ).length:ℤ) - Z.length := by
  induction Z with
  | nil => simp [weight]
  | cons i Z ih =>
    simp only [weight,List.map_cons,List.sum_cons,List.filter_cons,List.length_cons] at *
    rw [ih]
    cases h : γ i <;> simp [Branched.signs,h] <;> omega

theorem local_count (γ : Fin n → Bool) (Z : List (Fin n)) (L : Set (Fin n))
    (a : Z.Nodup) (b : ∀ i ∈ Z, i ∈ L)
    (e : -2 ≤ weight (Branched.signs γ) Z) (r : (rows γ L).card ≤ H) :
    Z.length ≤ 2*H+2 := by
  have sub : (Z.filter γ).toFinset ⊆ rows γ L := by
    intro i h
    obtain ⟨t,g⟩ := List.mem_filter.mp (List.mem_toFinset.mp h)
    exact in_rows.mpr ⟨b i t,g⟩
  have h := (card_le_card sub).trans r
  rw [List.toFinset_card_of_nodup (a.filter _)] at h
  rw [sign_count] at e
  omega

/-! Package the actual addresses of the flipped axes in a short record as a small covering set. -/
theorem entries (v : OpenInput lit x U) (m : k < x.count)
    (r : (keyAt lit x k).1.card ≤ H) :
    ∃ B : Finset ℕ, B.card ≤ 2*H+2 ∧ ∀ i : Fin x.width,
      x.changed i.val = true → i ∈ Branched.Reduce.Peel.zone x.width x.1 k → i.val ∈ B := by
  obtain ⟨π,K,y,_,_⟩ := v.licensed
  obtain ⟨j,a,q⟩ := y.point m
  obtain ⟨Z,h,b,e⟩ := q.side
  have low : -2 ≤ weight (sides lit x) Z := by
    have l : -1 ≤ sides lit x j := by unfold sides Branched.signs; split <;> decide
    have u : onSide {i | i ∈ U} (sides lit x) a ≤ 1 := by
      unfold onSide sides Branched.signs
      split_ifs <;> decide
    omega
  refine ⟨Z.toFinset.image Fin.val,card_image_le.trans ((List.toFinset_card_le Z).trans
    (local_count (colors x.width lit) Z (Branched.Reduce.Peel.zone x.width x.1 k)
      h (fun i t => (q.area i).mpr ((b i).mp t).1) low r)),?_⟩
  intro i z w
  exact mem_image.mpr ⟨i,List.mem_toFinset.mpr ((b i).mpr
    ⟨(q.area i).mp w,(y.readable.flip i).mp z⟩),rfl⟩

/-! An interior split after record k introduces a changed axis at k+1. The old axis survives, so nestedness confines both axes to any later enclosing zone. -/
theorem incoming (v : Bands.Compact x.width lit x.1)
    (a : p < (stops lit x).1) (l : start (build lit x) p ≤ k)
    (e : k + 1 < stop (build lit x) p)
    (r : j ∈ Branched.Reduce.Peel.zone x.width x.1 k)
    (t : k < q) (b : q < x.count)
    (m : j ∈ Branched.Reduce.Peel.zone x.width x.1 q)
    (z : Fin x.width) (u : k+1 = enter (build lit x) p z.val) :
    z ∈ Branched.Reduce.Peel.zone x.width x.1 q := by
  rw [stop_eq a] at e
  rw [start_eq a.le] at l
  have c := (one_page v a l (Nat.le_succ k) (Nat.le_of_lt_succ e)).1 r
  have h := (membership v a (l.trans (Nat.le_succ k)) (Nat.le_of_lt_succ e) z).mpr u.ge
  rcases (show k+1 ≤ q from t).eq_or_lt with g|g
  · rwa [← g]
  exact v.nested b g c m h

theorem once_plan (v : OpenInput lit x U) : Once (build lit x) := by
  obtain ⟨_,_,u,_⟩ := v.licensed
  exact (outline v.compact).unique u.masks

end

/-! Along one fixed axis the sets of positive rows are nested. Their cardinality and the pivot bit already distinguish the page ends. -/
section
variable {j : Fin x.width}

def shortEnds (lit : Mem Bool) (x : Job F) (j : Fin x.width) (H : ℕ) :=
  (range (stops lit x).1).filter fun p =>
    j ∈ Branched.Reduce.Peel.zone x.width x.1 ((stops lit x).2 p) ∧
      (keyAt lit x ((stops lit x).2 p)).1.card ≤ H

def encodeEnd (lit : Mem Bool) (x : Job F) (p : ℕ) :=
  let c := keyAt lit x ((stops lit x).2 p)
  (c.1.card,c.2)

theorem separated (v : Bands.Compact x.width lit x.1)
    (a : p ∈ shortEnds lit x j H) (b : q ∈ shortEnds lit x j H) (lt : p < q) :
    encodeEnd lit x p ≠ encodeEnd lit x q := by
  intro e
  have eq₂ := congrArg Prod.snd e
  have eq₁ := congrArg Prod.fst e
  have r := mem_range.mp (mem_filter.mp b).1
  apply no_repeat v lt r
  refine Prod.ext ?_ ?_
  swap
  · exact eq₂
  refine eq_of_subset_of_card_le ?_ eq₁.symm.le
  have u := v.nested (valid_end r).1 (strict_end lt r) (mem_filter.mp a).2.1 (mem_filter.mp b).2.1
  intro i h
  exact in_rows.mpr ⟨u (in_rows.mp h).1,(in_rows.mp h).2⟩

theorem short_count (v : Bands.Compact x.width lit x.1) (j : Fin x.width) (H : ℕ) :
    (shortEnds lit x j H).card ≤ (H+1)*2 := by
  let T := (range (H+1)) ×ˢ (univ : Finset Bool)
  have h : (shortEnds lit x j H).card ≤ T.card := by
    apply card_le_card_of_injOn (encodeEnd lit x)
    · exact fun i a => mem_product.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp a).2.2),mem_univ _⟩
    intro i a k b e
    rcases lt_trichotomy i k with l|l|l
    · exact (separated v a b l e).elim
    · exact l
    exact (separated v b a l e.symm).elim
  simpa [T] using h

end

/-! Use the largest short zone on this axis. Every preceding short visit is charged to a page end or to a changed axis in that zone. -/
section
variable {j : Fin x.width} {U : List (Fin x.width)}
  {w : Plan} {d : Table} {l : ℕ}

def touches (lit : Mem Bool) (x : Job F) (j : Fin x.width) (k : ℕ) :=
  k < x.count ∧ j ∈ Branched.Reduce.Peel.zone x.width x.1 k ∧
    ∃ l < (table (build lit x)).1, finalPos (build lit x) l = k

theorem short_cover (v : OpenInput lit x U) (r : touches lit x j q)
    (s : (keyAt lit x q).1.card ≤ H) :
    ∃ B : Finset ℕ, B.card ≤ 4*H+5 ∧
      ∀ k ≤ q, touches lit x j k → (keyAt lit x k).1.card ≤ H → k+1 ∈ B := by
  obtain ⟨T,u,m⟩ := entries v r.1 s
  have y := once_plan v
  obtain ⟨f,g⟩ := y.assign
  refine ⟨insert (q+1) (((shortEnds lit x j H).image (stop (build lit x))) ∪ T.image f),?_,?_⟩
  · apply (card_insert_le ..).trans
    apply (Nat.succ_le_succ (card_union_le ..)).trans
    have p := card_image_le (s:=shortEnds lit x j H) (f:=stop (build lit x))
    have a := card_image_le (s:=T) (f:=f)
    have t := short_count v.compact j H
    omega
  rintro k e ⟨_,h,l,b,rfl⟩ d₀
  rw [mem_insert]
  rcases e.eq_or_lt with z|z
  · exact Or.inl (congrArg Nat.succ z)
  right
  obtain ⟨p,a,b₁,c⟩ := final_event (outline v.compact).proper y b
  change p < (stops lit x).1 at a
  rcases c with c|⟨i,o,t,c⟩
  · apply mem_union_left
    refine mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_range.mpr a,?_⟩,c.symm⟩
    rw [stop_eq a] at c
    rw [← Nat.succ.inj c]
    exact ⟨h,d₀⟩
  apply mem_union_right
  refine mem_image.mpr ⟨i,?_,(g i o p t).trans c.symm⟩
  let j₀ : Fin x.width := ⟨i,mem_range.mp (mem_filter.mp o).1⟩
  exact m j₀ (mem_filter.mp o).2
    (incoming v.compact a b₁ (c.trans_lt t.2.2) h z r.1 r.2.1 j₀ c)

end

end

/-! Count large packets containing a given axis directly at their physical indices. The reversed order of reading a stack does not affect this count. -/
section
open Branched Branched.Reduce Branched.Rescan.Period
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n H D k p q a b : ℕ}
  {γ : Fin n → Bool} {lit : Mem Bool} {i : Fin n}
  {t : Replace.Packet F} {vs : List (Slip F (Fin n))} {x : Job F}

def high (t : Replace.Packet F) (γ : Fin n → Bool) (H : ℕ) (i : Fin n) (k : ℕ) :=
  i ∈ Peel.zone n t k ∧ H < (rows γ (Peel.zone n t k)).card

theorem counted (e : Read (orderTag n t) 0 vs) :
    ((range vs.length).filter (high t γ H i)).card =
    ((vs.map Bands.stamp).filter (tallAt γ H i)).length := by
  induction vs with
  | nil => simp
  | cons x vs ih =>
    rw [Read,Nat.zero_add,has_note] at e
    have u := ih e.2
    have h : high t γ H i vs.length ↔ tallAt γ H i (Bands.stamp x) = true := by
      rw [high,(ranked e.1.2).area,tallAt,decide_eq_true_eq]
    have d : vs.length ∉ (range vs.length).filter (high t γ H i) := by simp
    rw [List.length_cons,range_add_one,filter_insert,List.map_cons,List.filter_cons]
    by_cases j : high t γ H i vs.length
    · rw [ite_eq_left j,ite_eq_left (h.mp j),card_insert_of_notMem d,List.length_cons,u]
    rw [ite_eq_right j,ite_eq_right (mt h.mpr j),u]

theorem large_indices (v : Bands.Compact n lit t)
    (s : Stature n (colors n lit) H D t) (i : Fin n) :
    ((range t.1).filter (high t (colors n lit) H i)).card ≤ D := by
  obtain ⟨_,vs,h,_⟩ := v
  rw [h.1,counted h.2]
  exact s vs h i

end

/-! Partition the visits by the actual row count of the old record. Tall visits retain their old index and short visits use the local cover. -/
section
open Branched Branched.Reduce
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n H D k p q a b : ℕ}
  {γ : Fin n → Bool} {lit : Mem Bool} {i : Fin n}
  {t : Replace.Packet F} {vs : List (Slip F (Fin n))} {x : Job F}
variable {j : Fin x.width} {U : List (Fin x.width)}
  {w : Plan} {d : Table} {l : ℕ}

section
open Branched.Rescan.Period

def reached (lit : Mem Bool) (x : Job F) (j : Fin x.width) :=
  (range x.count).filter (touches lit x j)

theorem short_visits (v : OpenInput lit x U) (H : ℕ) (j : Fin x.width) :
    ((reached lit x j).filter fun k => (keyAt lit x k).1.card ≤ H).card ≤ 4*H+5 := by
  let S := (reached lit x j).filter fun k => (keyAt lit x k).1.card ≤ H
  change S.card ≤ _
  by_cases a : S.Nonempty
  · have h := mem_filter.mp (S.max'_mem a)
    obtain ⟨B,u,g⟩ := short_cover v (mem_filter.mp h.1).2 h.2
    refine le_trans ?_ u
    apply card_le_card_of_injOn Nat.succ
    · intro i e
      have t := mem_filter.mp e
      exact g i (S.le_max' _ e) (mem_filter.mp t.1).2 t.2
    exact fun _ _ _ _ e => Nat.succ.inj e
  simp [not_nonempty_iff_eq_empty.mp a]

theorem reach_bound (v : OpenInput lit x U)
    (s : Stature x.width (colors x.width lit) H D x.1) (j : Fin x.width) :
    (reached lit x j).card ≤ 4*H+5+D := by
  have g : reached lit x j ⊆
      ((reached lit x j).filter fun k => (keyAt lit x k).1.card ≤ H) ∪
      ((range x.1.1).filter (high x.1 (colors x.width lit) H j)) := by
    intro i e
    rcases le_or_gt (keyAt lit x i).1.card H with a|a
    · exact mem_union_left _ (mem_filter.mpr ⟨e,a⟩)
    have h := mem_filter.mp e
    exact mem_union_right _ (mem_filter.mpr ⟨h.1,h.2.2.1,a⟩)
  exact (card_le_card g).trans ((card_union_le ..).trans
    (add_le_add (short_visits v H j) (large_indices v.compact s j)))

end

/-! Each visit in the compressed job maps injectively to the last old index of its slot. Combine both charges on that same axis. -/
section
open Branched.Rescan.Period Compressed Nested

theorem shallow (v : OpenInput lit x U)
    (s : Stature x.width (colors x.width lit) H D x.1) :
    Shallow (lit,x) (4*H+5+D) := by
  obtain ⟨g,r⟩ := v.result.1.runs
  intro i b
  let j : Fin x.width := ⟨i,b⟩
  apply le_trans _ (reach_bound v s j)
  apply card_le_card_of_injOn (finalPos (build lit x))
  · intro k w
    obtain ⟨t,h⟩ := mem_filter.mp w
    have l := mem_range.mp t
    have u : finalPos (build lit x) k < x.count := r.top l
    refine mem_filter.mpr ⟨mem_range.mpr u,u,?_,k,l,rfl⟩
    have z : (g j).val = i := r.axes j
    rw [← z] at h
    exact (r.zone l j).mp ((in_mask l g j).mp h)
  intro k a l b e
  have y := once_plan v
  have d := (outline v.compact).proper
  rcases lt_trichotomy k l with t|t|t
  · exact ((final_strict d y t (mem_range.mp (mem_filter.mp b).1)).ne e).elim
  · exact t
  exact ((final_strict d y t (mem_range.mp (mem_filter.mp a).1)).ne e.symm).elim

end

end

end NR53.Postorder.Split.Pages.LocalPath
