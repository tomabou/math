import NR53.TieLabPieceArchive
import NR53.RibbonReady
import NR53.PageSource
import NR53.TileSlices
import NR53.TieLabObserveRanges

/-! A repeated wide support and pivot in a ribbon would force identical intermediate entries. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Forest
open Finset Matrix Module Skew Skew.Hubs Front Wedge Wedge.Spin Phys Classical Packing
open Phys.Bands Wedge.Spin.Fold Phys.Reader Branched Branched.Reduce
variable {F : Type} [Field F] [DecidableEq F] {n m c l k o d i j : ℕ}
  {κ κ' : Replace.Packet F} {lit : Mem Bool} {g h : Fin n → Bool}
  {L : Set (Fin n)} {xs ys : List (Bands.Stamp n)} {b u : Bands.Stamp n}
  {vs ws : List (Slip F (Fin n))} {D : Finset (Fin n)} {R : Finset ℕ}

def Separate : List (Bands.Stamp n) → Prop
  | [] => True
  | b::xs => (∀ c ys, xs = c::ys → b ≠ c) ∧ Separate xs

theorem merged_stamps (vs : List (Slip F (Fin n))) :
    ((Fold.fold vs).map Bands.stamp).Sublist (vs.map Bands.stamp) ∧ Separate ((Fold.fold vs).map Bands.stamp) := by
  induction vs with
  | nil => exact ⟨.refl _,trivial⟩
  | cons a vs ih =>
    rw [Fold.fold]
    cases v : Fold.fold vs with
    | nil =>
      rw [v] at ih
      exact ⟨.cons_cons _ ih.1,by simp [Fold.insert,Separate]⟩
    | cons y ys =>
      rw [v] at ih
      rw [Fold.insert]
      split
      · exact ⟨.cons _ ih.1,ih.2⟩
      next w =>
        refine ⟨.cons_cons _ ih.1,?_,ih.2⟩
        intro b ys z
        rw [List.map_cons] at z
        have p := (List.cons.inj z).1
        rw [← p]
        intro h
        exact w ⟨congrArg Prod.snd h,congrArg Prod.fst h⟩

theorem stamp_between (r : Ribbon g L [b,u,b]) (z : ¬Tiny b.1) : b = u := by
  have k := (r.inside (b:=b) (by simp)).1
  have y := (r.inside (b:=u) (by simp)).1
  have f := r.spine (.refl _) k k
  have t := r.pair (List.Sublist.cons b (.refl [u,b])) y (f.1 y)
  have e := Set.Subset.antisymm t.1 f.1
  have x := t.2 (wide_of_shape k z) (fun i w _ => f.1 w)
  have a : ¬ Tiny u.1 := by rw [← e];exact z
  have m := f.2 (wide_of_shape y a) (fun i w _ => t.1 w)
  refine Prod.ext e ?_
  unfold linked at x m
  grind

theorem cannot_follow (r : Ribbon g L (b::xs)) (v : Separate (b::xs)) (z : ¬ Tiny b.1) :
    b ∉ xs := by
  intro w
  cases xs with
  | nil => simp at w
  | cons u xs =>
    have k : b ≠ u := v.1 u xs rfl
    have u₀ := (List.mem_cons.mp w).resolve_left k
    have t : [b,u,b].Sublist (b::u::xs) :=
      .cons_cons _ (.cons_cons _ (List.singleton_sublist.mpr u₀))
    exact k (stamp_between (r.sub t) z)

theorem no_repeat (r : Ribbon g L xs) (v : Separate xs) (z : ¬ Tiny b.1)
    (h : [b,b].Sublist xs) : False := by
  induction xs with
  | nil => simp at h
  | cons u xs ih =>
    rcases List.sublist_cons_iff.mp h with y|⟨a,t,w⟩
    · exact ih (r.sub (.cons _ (.refl _))) v.2 y
    cases t
    exact cannot_follow r v z (List.singleton_sublist.mp w)

/-! After merging adjacent equal pivots the entire support and its pivot color identify a unique surviving entry. -/
structure Economy (n : ℕ) (lit : Mem Bool) (κ : Replace.Packet F) : Prop where
  compact : Bands.Compact n lit κ
  distinct : ∀ i j, i < j → j < κ.1 → Reduce.Peel.zone n κ i = Reduce.Peel.zone n κ j →
    lit (fetch κ i).1.1 = lit (fetch κ j).1.1 → False

theorem economy_of_stack (q : Stack n κ (broad (Fold.fold vs)))
    (r : Ribbon (colors n lit) L (vs.map Bands.stamp)) : Economy n lit κ := by
  let ws := broad (Fold.fold vs)
  have e : (ws.map Bands.stamp).Sublist ((Fold.fold vs).map Bands.stamp) := List.filter_sublist.map _
  obtain ⟨d,v⟩ := merged_stamps vs
  have a := r.sub d
  have k := a.sub e
  have z : ∀ b ∈ ws.map Bands.stamp, ¬Tiny b.1 := by
    intro b m
    obtain ⟨x,p,rfl⟩ := List.mem_map.mp m
    simpa [Bands.stamp,tiny] using (List.mem_filter.mp p).2
  refine ⟨⟨L,ws,q,k,z⟩,?_⟩
  intro i j h l g u
  obtain ⟨b,c,x,y,w⟩ := pair_rank q.2 h (l.trans_eq q.1)
  rw [y.area,x.area] at g
  rw [y.pin,x.pin] at u
  have p := k.same z w (congrArg (rows (colors n lit)) g.symm) u.symm
  have m := z b (w.subset (by simp))
  have s := Prod.ext g.symm p.2
  rw [← s] at w
  exact no_repeat a v m (w.trans e)

theorem economy_of_trace (u : Organized (colors n lit) κ)
    (q : Reduce.Peel.Trace n κ κ') : Economy n lit κ' := by
  obtain ⟨_,_,y,r⟩ := u
  obtain ⟨_,a,b⟩ := q
  rw [same_shape y.2 a.2 (y.1.symm.trans a.1)] at r
  exact economy_of_stack b r

/-! Counting the two possible colors on a laminar family in a selected domain. -/
def symbolAt (g : Fin n → Bool) (lit : Mem Bool) (κ : Replace.Packet F) (k : ℕ) :=
  (Bands.rows g (Reduce.Peel.zone n κ k),lit (fetch κ k).1.1)

theorem code_count (t : Bands.Compact n lit κ) (r : Fin m → ℕ)
    (z : ∀ i, r i < κ.1)
    (w : ∀ i, Bands.rows g (Reduce.Peel.zone n κ (r i)) ⊆ D)
    (v : Function.Injective (fun i => symbolAt g lit κ (r i))) : m ≤ 4*D.card+2 := by
  let a := fun i => symbolAt g lit κ (r i)
  let b := Finset.univ.image a
  let c := b.image Prod.fst
  have pick (X) (d : X ∈ c) :
      ∃ i : Fin m, Bands.rows g (Reduce.Peel.zone n κ (r i)) = X := by
    obtain ⟨p,h,rfl⟩ := mem_image.mp d
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact ⟨i,rfl⟩
  have h : Contacts.Laminar c := by
    intro X h Y k q u l
    obtain ⟨i,rfl⟩ := pick _ h
    obtain ⟨j,rfl⟩ := pick _ k
    have o := (Bands.in_rows.mp u).1
    have p := (Bands.in_rows.mp l).1
    rcases lt_trichotomy (r i) (r j) with d|d|d
    · exact .inl (Bands.rows_sub (t.nested (z j) d o p))
    · rw [d];exact .inl Subset.rfl
    exact .inr (Bands.rows_sub (t.nested (z i) d p o))
  have bound := h.count (M:=D) (fun X y => by obtain ⟨i,rfl⟩ := pick X y;exact w i)
  have f : b ⊆ c ×ˢ (univ : Finset Bool) :=
    fun x e => mem_product.mpr ⟨mem_image.mpr ⟨x,e,rfl⟩,mem_univ _⟩
  have p := card_le_card f
  have d : b.card = m := by
    rw [show b = univ.image a from rfl,card_image_of_injective _ v,card_univ,Fintype.card_fin]
  rw [d,card_product,card_univ,Fintype.card_bool] at p
  omega

theorem all_rows (L : Set (Fin n)) :
    Bands.rows (fun _ => true) L = Finset.univ.filter fun i => i ∈ L := by
  ext i
  simp [Bands.in_rows]

theorem Economy.all_codes (v : Economy n lit κ) (z : ∀ i ∈ R, i < κ.1) :
    Set.InjOn (symbolAt (fun _ : Fin n => true) lit κ) R := by
  intro i x j y h
  obtain ⟨e,p⟩ := Prod.mk.inj h
  rw [all_rows,all_rows] at e
  have w : Reduce.Peel.zone n κ i = Reduce.Peel.zone n κ j := by
    ext k
    simpa using congrArg (fun X : Finset (Fin n) => k ∈ X) e
  rcases lt_trichotomy i j with r|r|r
  · exact (v.distinct _ _ r (z _ y) w p).elim
  · exact r
  exact (v.distinct _ _ r (z _ x) w.symm p.symm).elim

/-! Both record count and page count are bounded in each single embedded top component. -/
section
variable {e : Fin m ↪ Fin n}

theorem Economy.width (v : Economy n lit κ) (z : c+l ≤ κ.1)
    (u : ∀ i, c ≤ i → i < c+l → Reduce.Peel.zone n κ i ⊆ Set.range e)
    (nz : 0 < m) : l ≤ 10*m := by
  let r := fun i : Fin l => c+i.val
  let D := Finset.univ.image e
  have a (i) : r i < κ.1 := (Nat.add_lt_add_left i.isLt c).trans_le z
  have t (i : Fin l) : Bands.rows (fun _ => true) (Reduce.Peel.zone n κ (r i)) ⊆ D := by
    intro j b
    obtain ⟨k,h⟩ := u _ (Nat.le_add_right c i.val) (Nat.add_lt_add_left i.isLt c)
      (Bands.in_rows.mp b).1
    exact mem_image.mpr ⟨k,mem_univ _,h⟩
  have j := v.all_codes (R:=range κ.1) (fun _ h => mem_range.mp h)
  have w : l ≤ 4*D.card+2 := by
    refine code_count v.compact r a t ?_
    intro i k h
    have d : r i = r k := j (mem_range.mpr (a i)) (mem_range.mpr (a k)) h
    exact Fin.ext (Nat.add_left_cancel d)
  have s : D.card = m := by
    rw [show D = univ.image e from rfl,card_image_of_injective _ e.injective,
      card_univ,Fintype.card_fin]
  omega

theorem Economy.keys (v : Economy n lit κ) (r : Fin l → ℕ)
    (z : ∀ i, r i < κ.1)
    (u : ∀ i, Reduce.Peel.zone n κ (r i) ⊆ Set.range e)
    (t : Function.Injective (fun i => badge n lit κ (r i))) :
    l ≤ 4*(Finset.univ.filter (fun i : Fin m => lit (e i).val = true)).card+2 := by
  let b := Finset.univ.filter (fun i : Fin m => lit (e i).val = true)
  rw [← card_image_of_injective b e.injective]
  refine code_count (g:=colors n lit) v.compact r z ?_ t
  intro i j p
  obtain ⟨f,k⟩ := Bands.in_rows.mp p
  obtain ⟨w,rfl⟩ := u i f
  exact mem_image.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,k⟩,rfl⟩

end

/-! The end of each old page remains an interval boundary after a postorder update. -/
section
open Postorder Postorder.Split Contacts.Remap
variable {x : Postorder.Job F} {δ : Postorder.Split.Table} {e : Fin m ↪ Fin n}
  {P : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)} {π p σ : Fin n → ℤ} {r : Bool}

theorem still_tip {Z : List (Fin x.width)}
    (u : Pages.ValidInput lit x Z) (w : j < (Pages.stops lit x).1) :
    let r := (Pages.update lit x).1
    ∃ k < r.1, Runs.tip r k = (Pages.stops lit x).2 j := by
  let r := (Pages.update lit x).1
  let s := (Pages.stops lit x).2 j
  have c := Runs.from_update u
  obtain ⟨l,t⟩ := Pages.valid_end w
  obtain ⟨k,b,y,q⟩ := c.inside l
  change cut r k ≤ s at y
  change s < cut r (k+1) at q
  refine ⟨k,b,?_⟩
  have h := u.result.1.partition.walk k b
  let m := (r.2 k).1
  have z : m < (Pages.stops lit x).1 := h.page
  have a : Split.start (Pages.build lit x) m ≤ cut r k := h.lower
  have d : cut r (k+1) ≤ Split.stop (Pages.build lit x) m := h.upper
  rw [Pages.start_eq z.le] at a
  rw [Pages.stop_eq z] at d
  have v : s ≤ Runs.tip r k := Nat.le_sub_one_of_lt q
  refine Eq.symm (le_antisymm v (le_of_not_gt ?_))
  intro e
  have f : s+1 < x.count := lt_of_le_of_lt e (c.room b)
  have o : s+1 ≤ (Pages.stops lit x).2 m := le_trans e (Nat.sub_le_iff_le_add.mpr d)
  exact (Pages.edge_test l).mp t f ((Pages.constant z (a.trans y) (Nat.le_of_succ_le o)).symm.trans
    (Pages.constant z (a.trans (y.trans (Nat.le_succ _))) o))

theorem stop_injective (u : Pages.ValidInput lit x []) :
    let r := (Pages.update lit x).1
    Set.InjOn (fun k => Pages.keyAt lit x (Runs.tip r k)) (range r.1) := by
  let r := (Pages.update lit x).1
  let s := Pages.stops lit x
  let f := fun k => Pages.keyAt lit x (Runs.tip r k)
  let g := fun k => Pages.keyAt lit x (s.2 k)
  have m : Set.InjOn g (range s.1) := by
    intro i a j b h
    rcases lt_trichotomy i j with l|l|l
    · exact (Pages.no_repeat u.compact l (mem_range.mp b) h).elim
    · exact l
    exact (Pages.no_repeat u.compact l (mem_range.mp a) h.symm).elim
  have l : (range s.1).image g ⊆ (range r.1).image f := by
    intro y e
    obtain ⟨i,t,rfl⟩ := mem_image.mp e
    obtain ⟨k,b,z⟩ := still_tip u (mem_range.mp t)
    exact mem_image.mpr ⟨k,mem_range.mpr b,congrArg (Pages.keyAt lit x) z⟩
  have q : r.1 ≤ s.1 := u.result.1.bound
  have e := card_le_card l
  rw [card_image_iff.mpr m,card_range] at e
  have b := q.trans e
  exact card_image_iff.mp (le_antisymm card_image_le (by rw [card_range];exact b))

/-! Transport local counting bounds to the retied table even when pivots have been reselected. -/
section

theorem fresh_zone (x : Postorder.Job F) (k : ℕ) (l : k < x.count) :
    Reduce.Peel.zone x.width x.refreshed k = Reduce.Peel.zone x.width x.1 k := by
  ext i
  change (x.newFlags k).2.2.2.2 i.val = true ↔ (x.flags k).2.2.2.2 i.val = true
  rw [Postorder.Job.newFlags,tab_in _ _ l,Postorder.Job.actions,tab_in _ _ l]

variable [NeZero x.width]

theorem Economy.local_size (v : Economy x.width lit x.1)
    {e : Fin m ↪ Fin x.width} (nz : 0 < m)
    {α : Spin.Structure (Fin x.width)} {π p σ : Fin x.width → ℤ}
    {A : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F)}
    {P : FamilyOut F (Fin x.width)}
    (u : Entire e α)
    (t : Kept (orderTag x.width x.refreshed).Known r c α π p σ P A)
    (q : c+α.nodes ≤ x.count) :
    α.nodes ≤ 10*m := by
  refine v.width (e:=e) q ?_ nz
  intro i h b
  rw [← fresh_zone x i (b.trans_le q)]
  exact (show Reduce.Peel.zone x.width x.refreshed i ⊆ α.zone from restricted t h b).trans
    u.size.subset

theorem Economy.page_bound (v : Economy x.width lit x.1)
    (u : Pages.ValidInput lit x []) {e : Fin m ↪ Fin x.width}
    {α : Spin.Structure (Fin x.width)} {π p σ : Fin x.width → ℤ}
    {A : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F)}
    {P : FamilyOut F (Fin x.width)}
    (a : Entire e α) (t : Kept (orderTag x.width x.refreshed).Known r c α π p σ P A)
    (z : i+l ≤ (Pages.update lit x).1.1)
    (g : ∀ j < l, c ≤ Runs.tip (Pages.update lit x).1 (i+j) ∧
      Runs.tip (Pages.update lit x).1 (i+j) < c+α.nodes) :
    l ≤ 4*(Finset.univ.filter fun k : Fin m => lit (e k).val = true).card+2 := by
  let r := (Pages.update lit x).1
  let s (j : Fin l) := Runs.tip r (i+j.val)
  have w (j : Fin l) : i+j.val < r.1 := (Nat.add_lt_add_left j.isLt _).trans_le z
  have y (j : Fin l) : s j < x.count := (Runs.from_update u).room (w j)
  refine v.keys s y ?_ ?_
  · intro j
    rw [← fresh_zone x _ (y j)]
    obtain ⟨b,c₀⟩ := g _ j.isLt
    exact (show Reduce.Peel.zone x.width x.refreshed (s j) ⊆ α.zone from
      restricted t b c₀).trans a.size.subset
  intro j k h
  exact Fin.ext (Nat.add_left_cancel (stop_injective u
    (mem_range.mpr (w j)) (mem_range.mpr (w k)) h))

end

/-! A fast directory can include singleton axes outside the real archive. -/
section
open Branched.Refill Postorder.Split.Pages.Compressed Observed
variable {cuts : Postorder.Split.Table} {pos : Mem ℕ} {vs₀ : Fast.Ranges}
  {y : Refill.File F} {labels : Mem ℕ} {fees : Mem ℤ} {a : ℕ}

theorem valid_full (h : Kept (orderTag n κ).Known r 0 α π p σ P A) (size : κ.1 = α.nodes)
    (z : Runs.Blocks κ.1 (fun o => (κ.2.1.2 o).1) cuts) :
    Runs.Valid (jobAt n κ) cuts := by
  have t := h.taped
  refine ⟨z,?_,fun _ _ => rfl,fun _ _ => rfl,Nat.zero_le _,?_,?_⟩
  · apply Postorder.sound (e:=Equiv.refl _) (L:=α.zone)
    have b := t.span
    rw [zero_add,← size] at b
    exact b
  · intro _ _ e
    exact (Bool.false_ne_true e).elim
  intro o b
  obtain ⟨j,_,f,hj,_⟩ := t.colors (Nat.zero_le o)
    (by rw [zero_add,← size];exact b)
  change (κ.2.1.2 o).1 = j.val at f
  change rectangle κ.1 n κ.2.2 o j.val = 1 at hj
  rw [rectangle_in _ (show o < κ.1 from b) j.isLt] at hj
  change κ.2.2 o (κ.2.1.2 o).1 = 1
  rwa [f]

theorem fast_full (t : Kept (orderTag n κ).Known r 0 α π p σ P A)
    (size : κ.1 = α.nodes)
    (z : Runs.Blocks κ.1 (fun o => (κ.2.1.2 o).1) cuts)
    (w : Postorder.Split.Pages.Compressed.Tracks (boundPacket n κ) cuts pos)
    (h : κ.2.1.1 = n) (labels : Mem ℕ) (fees : Mem ℤ) (a : ℕ) :
    Fast.Good (emptyPage n a labels fees κ) (ranges n κ cuts pos) := by
  have v := valid_full t size z
  refine ⟨z,?_,?_,?_⟩
  · intro k b i e
    change k < cuts.1 at b
    change i < n at e
    change cut cuts k ≤ Runs.Short.grid (Observed.layout n κ) cuts k i ∧
      Runs.Short.grid (Observed.layout n κ) cuts k i ≤ cut cuts (k+1)
    rw [Runs.Short.grid_read b e,start_value v b e]
    exact ⟨le_max_left _ _,max_le (z.step _ b).le
      (Pages.seen_by (x:=(jobAt n κ).1) (z.upper b) ⟨i,e⟩)⟩
  · intro k b o l u i e
    dsimp only [ranges,Fast.spans] at b l u
    change i < n at e
    have m := u.trans_le (z.upper b)
    change ((jobAt n κ).flags o).2.2.2.2 i = true ↔
      Runs.Short.grid (Observed.layout n κ) cuts k i ≤ o
    rw [Runs.Short.grid_read b e,start_value v b e,max_le_iff,and_iff_right l,
      ← v.present b l u e,Runs.area_iff m,and_iff_right (show i < (jobAt n κ).width from e)]
  intro k b o l u i e f
  dsimp only [ranges,Fast.spans] at b l u
  change i < n at e
  change Fast.targets (Observed.layout n κ) cuts pos k i = o
  rw [Fast.targets_at b e]
  change pos (k*κ.2.1.1+tab 0 n id i) = o
  rw [h,tab_in _ _ e,id_eq]
  change κ.2.2 o i - (if decide (i = (κ.2.1.2 o).1) then 1 else 0) ≠ 0 at f
  have g : i ≠ (κ.2.1.2 o).1 := by
    intro r
    have t : κ.2.2 o (κ.2.1.2 o).1 = 1 := v.unit o (u.trans_le (z.upper b))
    rw [r,t,ite_eq_left (decide_eq_true rfl),sub_self] at f
    exact f rfl
  rw [ite_eq_right (show decide (i = (κ.2.1.2 o).1) ≠ true from
    fun p => g (of_decide_eq_true p)),sub_zero] at f
  exact w k b o l u i e g f

/-! Use local accounting and the original page boundaries for a repeated-pivot directory. -/
structure Directory (n : ℕ) (lit : Mem Bool) (y : Refill.File F) (v : Fast.Ranges) : Prop where
  actual : y.width = n
  indexed : Fast.Good y v
  small : y.count ≤ 10*n
  short : v.1.1 ≤ 4*(Bands.rowSet n lit).card+2
  row : ∀ o < y.count, ∃ i ∈ Reduce.Peel.zone n y.tape o, lit i.val = true
  piece : ∀ {m : ℕ} {e : Fin m ↪ Fin n} {α : Spin.Structure (Fin n)} {c : ℕ}
      {π p σ : Fin n → ℤ} {P : FamilyOut F (Fin n)}
      {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)},
    0 < m → Entire e α →
    Kept (orderTag n y.tape).Known true c α π p σ P A → c+α.nodes ≤ y.count →
    α.nodes ≤ 10*m ∧ ∀ i l, i+l ≤ v.1.1 →
      (∀ j < l, c ≤ Runs.tip v.1 (i+j) ∧ Runs.tip v.1 (i+j) < c+α.nodes) →
      l ≤ 4*(Finset.univ.filter fun k : Fin m => lit (e k).val = true).card+2

def spansOf (lit : Mem Bool) (x : Postorder.Job F) :=
  ranges x.width x.refreshed (Pages.update lit x).1 (spots (lit,x))

theorem Economy.directory [NeZero x.width]
    {α : Spin.Structure (Fin x.width)} {π p σ : Fin x.width → ℤ}
    {A : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F)}
    {P : FamilyOut F (Fin x.width)}
    (v : Economy x.width lit x.1) (u : Pages.ValidInput lit x [])
    (t : Kept (orderTag x.width x.refreshed).Known true 0 α π p σ P A)
    (l : x.count = α.nodes) (a : ℕ) (labels : Mem ℕ) (fees : Mem ℤ) :
    Directory x.width lit (emptyPage x.width a labels fees x.refreshed) (spansOf lit x) := by
  have h := fast_full t (show x.refreshed.1 = α.nodes from l) (Runs.from_update u)
    (correct_spots u) rfl labels fees a
  have nz : 0 < x.width := NeZero.pos _
  refine ⟨rfl,h,?_,?_,?_,?_⟩
  · exact v.width (e:=Function.Embedding.refl (Fin x.width)) (c:=0) (l:=x.count)
      (Nat.zero_add _).le (fun _ _ _ i _ => ⟨i,rfl⟩) nz
  · exact u.result.2
  · intro o b
    change ∃ i ∈ Reduce.Peel.zone x.width x.refreshed o, lit i.val = true
    rw [fresh_zone x _ b]
    exact (v.compact.live b).2
  intro m e γ c π' p' σ' P' A' z q k d
  exact ⟨v.local_size z q k d,fun _ _ j => v.page_bound u q k j⟩

end

end

end NR53.Repair.Actual.Forest
