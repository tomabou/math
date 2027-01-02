import NR53.DualSelectPaid
import NR53.RankEditTrace
import NR53.RankEditStep

/-! Posting times are consecutive integers starting at two. Zero denotes absence and one denotes the source. -/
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
open Classical
variable {p : ℕ}

structure Consecutive (E : Finset (Fin n)) (τ : Fin n → ℕ) (p : ℕ) : Prop where
  endAt : p = #E + 2
  bounded : ∀ i ∈ E, τ i < p
  unique : Set.InjOn τ E
  atTime : ∀ i ∈ E, τ i = ordinal E τ i + 2

theorem consecutive_empty (τ : Fin n → ℕ) : Consecutive ∅ τ 2 := by
  constructor <;> simp [Set.InjOn]

theorem Consecutive.append (c : Consecutive E τ p) (l : x ∉ E) :
    Consecutive (insert x E) (Function.update τ x p) (p+1) := by
  let f := Function.update τ x p
  have t : f x = p := Function.update_self ..
  have m (i : Fin n) (g : i ∈ E) : f i = τ i :=
    Function.update_of_ne (by rintro rfl;contradiction) _ _
  have e (i : Fin n) (g : i ∈ E) : f i < p := (m i g).trans_lt (c.bounded i g)
  change Consecutive _ f _
  constructor
  · rw [card_insert_of_notMem l,c.endAt]
  · intro i a
    rcases mem_insert.mp a with rfl|r
    · exact t.trans_lt (Nat.lt_succ_self _)
    exact Nat.lt_succ_of_lt (e i r)
  · intro i a j b y
    rcases mem_insert.mp a with rfl|r <;> rcases mem_insert.mp b with rfl|s
    · rfl
    · exact (e _ s).ne (y.symm.trans t) |>.elim
    · exact (e _ r).ne (y.trans t) |>.elim
    exact c.unique r s ((m i r).symm.trans (y.trans (m j s)))
  · intro i a
    rcases mem_insert.mp a with h|r
    · subst i
      have a : (insert x E).filter (fun z => f z < f x) = E := by
        ext j
        rw [mem_filter,mem_insert,t]
        exact ⟨fun g => g.1.resolve_left (fun y => g.2.ne (y ▸ t)),
          fun g => ⟨.inr g,e _ g⟩⟩
      rw [ordinal,a,t,c.endAt]
    have a : (insert x E).filter (fun z => f z < f i) = E.filter (fun z => τ z < τ i) := by
      ext j
      rw [mem_filter,mem_insert,mem_filter]
      constructor
      · rintro ⟨rfl|b,l'⟩
        · exact ((e i r).asymm (t ▸ l')).elim
        exact ⟨b,by rwa [m j b,m i r] at l'⟩
      · rintro ⟨b,y⟩
        exact ⟨.inr b,by rwa [m j b,m i r]⟩
    rw [ordinal,a,m i r]
    exact c.atTime i r

/-! The tentative order consists of the issued prefix followed by the untouched old leaves. Their numerical keys need only specify a relative order. -/
section

def joint (E : Finset (Fin n)) (τ : Fin n → ℕ) (p : ℕ) (ρ : Fin n → ℕ) (i : Fin n) :=
  if i ∈ E then τ i else p + ρ i

structure Mixed (H : ℕ) (S : Finset ℕ) (t : Book) (σ : Fin n → Bool)
    (E : Finset (Fin n)) (τ : Fin n → ℕ) (p : ℕ) (A : Finset (Fin n)) (ρ : Fin n → ℕ) :
    Prop where
  stream : Consecutive E τ p
  separate : Disjoint E A
  file : Shows H S t σ (E ∪ A) (joint E τ p ρ)

theorem Shows.start_mixed (d : Shows H S t σ A ρ) (τ : Fin n → ℕ) :
    Mixed H S t σ ∅ τ 2 A ρ := by
  refine ⟨consecutive_empty _,by simp,?_⟩
  rw [empty_union]
  exact d.restrict_order fun _ _ _ _ => by simp [joint]

namespace Mixed
variable (d : Mixed H S t σ E τ p A ρ)
include d

theorem crossing (e : x ∈ E) (l : i ∈ A) :
    joint E τ p ρ x < joint E τ p ρ i := by
  have r := disjoint_right.mp d.separate l
  simp only [joint,ite_eq_left e,ite_eq_right r]
  exact (d.stream.bounded _ e).trans_le (Nat.le_add_right ..)

theorem same_order (e : x ∈ A) (l : i ∈ A) :
    joint E τ p ρ x < joint E τ p ρ i ↔ ρ x < ρ i := by
  simp only [joint,ite_eq_right (disjoint_right.mp d.separate e),
    ite_eq_right (disjoint_right.mp d.separate l),Nat.add_lt_add_iff_left]

theorem strict : Set.InjOn ρ A := by
  intro i e j l y
  apply d.file.ranked (mem_union_right _ e) (mem_union_right _ l)
  simp only [joint,ite_eq_right (disjoint_right.mp d.separate e),
    ite_eq_right (disjoint_right.mp d.separate l),y]
end Mixed

end

/-! Read a time or reverse a recorded time. No old leaf from the suffix is exposed as a posting. -/
section

def whenAt (H : ℕ) (t : Book) (p i : ℕ) :=
  let z := priorCount H t (address t i) + 2
  if member t i && decide (z < p) then z else 0

def reverseAt (H : ℕ) (t : Book) (p j : ℕ) :=
  if decide (1 < j) && decide (j < p) then atRank H t (j-2)+1 else 0

namespace Mixed
variable (d : Mixed H S t σ E τ p A ρ)
include d

theorem prefix_time (e : i ∈ E) :
    ordinal (E ∪ A) (joint E τ p ρ) i + 2 = τ i := by
  rw [d.stream.atTime i e]
  unfold ordinal
  congr 2
  ext j
  rw [mem_filter,mem_union,mem_filter]
  constructor
  · rintro ⟨h|h,q⟩
    · exact ⟨h,by simpa only [joint,ite_eq_left h,ite_eq_left e] using q⟩
    exact ((d.crossing e h).not_ge q.le).elim
  rintro ⟨h,q⟩
  exact ⟨.inl h,by simpa only [joint,ite_eq_left h,ite_eq_left e] using q⟩

theorem future_time (e : i ∈ A) :
    p ≤ ordinal (E ∪ A) (joint E τ p ρ) i + 2 := by
  conv_lhs => rw [d.stream.endAt]
  exact Nat.add_le_add_right (card_le_card (fun j h =>
    mem_filter.mpr ⟨mem_union_left A h,d.crossing h e⟩)) _

theorem stamp (i : Fin n) :
    whenAt H t p i.val = if i ∈ E then τ i else 0 := by
  simp only [whenAt,Bool.and_eq_true,decide_eq_true_eq,d.file.member_iff i]
  by_cases l : i ∈ E
  · have e : i ∈ E ∪ A := mem_union_left _ l
    rw [d.file.prior_ordinal e,d.prefix_time l,ite_eq_left ⟨e,d.stream.bounded i l⟩,ite_eq_left l]
  rw [ite_eq_right l]
  apply ite_eq_right
  rintro ⟨e,h⟩
  rw [d.file.prior_ordinal e] at h
  exact h.not_ge (d.future_time ((mem_union.mp e).resolve_left l))

theorem back (e : i ∈ E) :
    reverseAt H t p (τ i) = i.val+1 := by
  have u := d.prefix_time e
  have b := d.stream.bounded i e
  have v := (d.file.inverse (mem_union_left A e)).2
  simp only [reverseAt,Bool.and_eq_true,decide_eq_true_eq,ite_eq_left
    (show 1 < τ i ∧ τ i < p by omega)]
  rwa [← u,Nat.add_sub_cancel,Nat.add_right_cancel_iff]

end Mixed

end

/-! Both directions of time lookup cost one tree path and a constant number of scalar accesses. -/
section
variable {p₀ : X → ℕ}

theorem paid_whenAt (h : Fixed F h₀) (t : Fixed F t₀) (p : Fixed F p₀) (i : Fixed F i₀)
    (x : I → X) :
    Paid F x (fun j => whenAt (h₀ (x j)) (t₀ (x j)) (p₀ (x j)) (i₀ (x j)))
      (fun j => (access (h₀ (x j)):ℝ)) := by
  have a := paid_priorCount h t (fixed_address t i) x
  have v := Fixed.var (F:=F) (X:=X × ℕ)
  have z := v.snd.inc (.num 2)
  have b := (v.fst.seq (fixed_member t i)).both (z.lt (v.fst.seq p))
  exact (Paid.input.pair a).thenFixed (b.branch z (.num 0)) (access_budget _)

theorem paid_reverseAt (h : Fixed F h₀) (t : Fixed F t₀) (p : Fixed F p₀) (i : Fixed F i₀)
    (x : I → X) :
    Paid F x (fun j => reverseAt (h₀ (x j)) (t₀ (x j)) (p₀ (x j)) (i₀ (x j)))
      (fun j => (access (h₀ (x j)):ℝ)) := by
  have a := paid_atRank h t (i.dec (.num 2)) x
  have v := Fixed.var (F:=F) (X:=X × ℕ)
  have b := v.fst.seq (((Fixed.num 1).lt i).both (i.lt p))
  exact (Paid.input.pair a).thenFixed
    (b.branch (v.snd.inc (.num 1)) (.num 0)) (access_budget _)

end

/-! Find the first pending old leaf from the length of the issued prefix. The anchor refers to the original axis number even after address redistribution. -/
def boundary (H : ℕ) (t : Book) (p : ℕ) : Anchor :=
  if p-2 < priorCount H t (tail t) then (true,atRank H t (p-2)) else (false,0)

theorem Shows.total_live (d : Shows H S t σ A ρ) :
    priorCount H t (tail t) = #A := by
  have l : ∀ i ∈ A, ρ i < A.sup ρ + 1 := fun i h => Nat.lt_succ_of_le (le_sup h)
  rw [d.prior_count (d.cut_last l),filter_true_of_mem l]

def Next (A : Finset (Fin n)) (ρ : Fin n → ℕ) (q : Anchor) :=
  (A = ∅ ∧ q = (false,0)) ∨ ∃ x ∈ A, q = (true,x.val) ∧ ∀ j ∈ A, ρ x ≤ ρ j

theorem Mixed.first (d : Mixed H S t σ E τ p A ρ) :
    Next A ρ (boundary H t p) := by
  have u : p-2 = #E := by rw [d.stream.endAt,Nat.add_sub_cancel]
  rw [boundary,u,d.file.total_live,card_union_of_disjoint d.separate]
  by_cases l : A.Nonempty
  · obtain ⟨x,h,f⟩ := exists_min_image A ρ l
    have v : (E ∪ A).filter (fun i => joint E τ p ρ i < joint E τ p ρ x) = E := by
      ext i
      rw [mem_filter,mem_union]
      exact ⟨fun e => e.1.resolve_right (fun j =>
        (f _ j).not_gt ((d.same_order j h).mp e.2)),fun e => ⟨.inl e,d.crossing e h⟩⟩
    have s := (d.file.inverse (mem_union_right E h)).2
    rw [ordinal,v] at s
    have g : #E < #E + #A := Nat.lt_add_of_pos_right (card_pos.mpr l)
    exact .inr ⟨x,h,by rw [ite_eq_left g,s],f⟩
  have z : A = ∅ := not_nonempty_iff_eq_empty.mp l
  exact .inl ⟨z,by simp [z]⟩

/-! Selecting the destination of an explicit posted direction costs two logarithmic descents. -/
section
variable {p₀ : X → ℕ}

theorem paid_boundary (h : Fixed F h₀) (t : Fixed F t₀) (p : Fixed F p₀) (x : I → X) :
    Paid F x (fun i => boundary (h₀ (x i)) (t₀ (x i)) (p₀ (x i)))
      (fun i => (access (h₀ (x i)):ℝ)) := by
  have a := paid_priorCount h t (t.fst.fst.fst.snd.fst.get (.num 0)) x
  have b := paid_atRank h t (p.dec (.num 2)) x
  have v := Fixed.var (F:=F) (X:=X × ℕ × ℕ)
  have m := (v.fst.seq p).dec (.num 2)
  exact (Paid.input.pair (a.pair b)).thenFixed ((m.lt v.snd.fst).by_test
    ((Fixed.bit true).pair v.snd.snd) ((Fixed.bit false).pair (.num 0))) (access_budget _)

end

/-! Appending the next selected primary affects no comparisons on the remaining keys. If the primary is the first pending axis, even its old leaf can be retained. -/
section
variable (d : Mixed H S t σ E τ p A ρ)

section

def bumped (E : Finset (Fin n)) (τ : Fin n → ℕ) (p : ℕ) (ρ : Fin n → ℕ) (x : Fin n) :=
  joint (insert x E) (Function.update τ x p) (p+1) ρ

variable {d}
theorem bumped_value (l : x ∉ E) (i : Fin n) :
    bumped E τ p ρ x i = if i ∈ E then τ i else if i = x then p else p+1+ρ i := by
  by_cases y : i = x
  · subst i;simp [bumped,joint,l]
  simp [bumped,joint,y]

theorem Mixed.relabel (d : Mixed H S t σ E τ p A ρ) (l : x ∉ E)
    (g : x ∈ A → ∀ i ∈ A, i ≠ x → ρ x < ρ i) :
    Shows H S t σ (E ∪ A) (bumped E τ p ρ x) := by
  apply d.file.restrict_order
  intro i a j b
  have c : i ∈ E → τ i < p := d.stream.bounded _
  have f : j ∈ E → τ j < p := d.stream.bounded _
  rw [bumped_value l,bumped_value l,joint,joint]
  have h : i = x → j ∉ E → j ≠ x → ρ i < ρ j := by
    rintro rfl y z
    exact g ((mem_union.mp a).resolve_left l) _ ((mem_union.mp b).resolve_left y) z
  have k : j = x → i ∉ E → i ≠ x → ρ j < ρ i := by
    rintro rfl y z
    exact g ((mem_union.mp b).resolve_left l) _ ((mem_union.mp a).resolve_left y) z
  by_cases u : i = x
  · subst i
    by_cases v : j = x
    · subst j;simp
    by_cases q : j ∈ E
    · simp only [l,q,↓reduceIte];have := f q;omega
    have := h rfl q v
    simp only [l,q,v,↓reduceIte];omega
  by_cases v : j = x
  · subst j
    by_cases q : i ∈ E
    · simp only [l,q,↓reduceIte];have := c q;omega
    have := k rfl q u
    simp only [l,q,u,↓reduceIte];omega
  simp only [u,v,↓reduceIte]
  by_cases e : i ∈ E
  · have := c e
    split_ifs <;> omega
  by_cases r : j ∈ E
  · have := f r
    split_ifs
    omega
  simp only [e,r,↓reduceIte];omega

end

/-! Moving the boundary requires no rebalancing. Opening a nonordinary position removes just one live old leaf. -/
section

include d

theorem Mixed.pass (e : x ∈ A) (g : ∀ i ∈ A, i ≠ x → ρ x < ρ i) :
    Mixed H S t σ (insert x E) (Function.update τ x p) (p+1) (A.erase x) ρ := by
  have l := disjoint_right.mp d.separate e
  refine ⟨d.stream.append l,disjoint_insert_left.mpr ⟨notMem_erase _ _,d.separate.mono_right
    (erase_subset ..)⟩,?_⟩
  rw [insert_union,← union_insert,insert_erase e]
  exact d.relabel l (fun _ => g)

theorem Mixed.drop (e : x ∈ A) :
    Mixed H S (remove H t x.val) σ E τ p (A.erase x) ρ := by
  refine ⟨d.stream,d.separate.mono_right (erase_subset ..),?_⟩
  have q : E ∪ A.erase x = (E ∪ A).erase x := by
    ext j
    simp only [mem_union,mem_erase]
    have l := disjoint_right.mp d.separate e
    grind
  rw [q]
  exact d.file.erase (mem_union_right _ e)

theorem Mixed.finish (l : A = ∅) : Shows H S t σ E τ := by
  have r := d.file
  rw [l,union_empty] at r
  exact r.restrict_order (fun i e j g => by simp [joint,e,g])

end

/-! An explicit direction goes immediately before the first future old leaf, or before the sentinel. The choice comes from the tree itself. -/
section

theorem Consecutive.inj (c : Consecutive E τ p) (b : Disjoint E A) (e : Set.InjOn ρ A) :
    Set.InjOn (joint E τ p ρ) (E ∪ A : Finset (Fin n)) := by
  intro i h j l eq
  have y {x : Fin n} (u : x ∈ E) : joint E τ p ρ x = τ x := ite_eq_left u
  have z {x : Fin n} (u : x ∈ A) : joint E τ p ρ x = p+ρ x := ite_eq_right (disjoint_right.mp b u)
  rcases mem_union.mp h with h|h <;> rcases mem_union.mp l with l|l
  · exact c.unique h l ((y h).symm.trans (eq.trans (y l)))
  · rw [y h,z l] at eq
    have := c.bounded i h
    omega
  · rw [z h,y l] at eq
    have := c.bounded j l
    omega
  · rw [z h,z l] at eq
    exact e h l (Nat.add_left_cancel eq)

include d in
theorem Mixed.place (l : x ∉ E) (r : x ∉ A) :
    Gap (E ∪ A) (bumped E τ p ρ x) x (boundary H t p) := by
  let f := bumped E τ p ρ x
  have atX : f x = p := by simp only [f,bumped_value l,l,↓reduceIte]
  have a (i : Fin n) (u : i ∈ E) : f i < p := by
    simp only [f,bumped_value l,ite_eq_left u]
    exact d.stream.bounded i u
  have b (i : Fin n) (u : i ∈ A) : f i = p+1+ρ i := by
    have w : i ≠ x := by rintro rfl;contradiction
    simp only [f,bumped_value l,ite_eq_right (disjoint_right.mp d.separate u),ite_eq_right w]
  change Gap _ f _ _
  rcases d.first with ⟨e,k⟩|⟨j,w,e,m⟩
  · refine .inl ⟨k,fun i h => ?_⟩
    rw [e,union_empty] at h
    exact (a _ h).trans_eq atX.symm
  refine .inr ⟨j,mem_union_right _ w,e,fun i h => ?_⟩
  rw [atX,b j w]
  rcases mem_union.mp h with h|h
  · have := a i h
    omega
  rw [b i h]
  have := m i h
  omega

end

/-! Insertion preserves joint order and is paid by the actual redistribution potential. -/
section

include d in
theorem Mixed.append (l : x ∉ E) (r : x ∉ A) (m : t.1.2 < limit H) :
    ∃ U, Mixed H U (Grown H t x σ (boundary H t p)) σ
        (insert x E) (Function.update τ x p) (p+1) A ρ ∧
      effort H t.1.1 (point t (boundary H t p)) + prepay H U ≤ perInsert H + prepay H S := by
  have z := d.relabel l (fun u => (r u).elim)
  have c := d.stream.append l
  have a : Disjoint (insert x E) A := disjoint_insert_left.mpr ⟨r,d.separate⟩
  have b := c.inj a d.strict
  rw [insert_union] at b
  obtain ⟨U,g,e⟩ := z.add (fun y => r ((mem_union.mp y).resolve_left l)) (d.place l r) b m
  exact ⟨U,⟨c,a,by rw [insert_union];exact g⟩,e⟩

end

end

/-! Paid commands for dropping an interrupted old leaf and inserting one actual posting. No anchor is provided by a script. -/
abbrev Insert := (ℕ × Book) × ℕ × ℕ × Bool
abbrev Delete := (ℕ × Book) × ℕ

def placeAt (z : Insert) :=
  add z.1.1 z.1.2 z.2.2.1 z.2.2.2 (boundary z.1.1 z.1.2 z.2.1)
def releaseAt (z : Delete) := remove z.1.1 z.1.2 z.2

def placeCost (z : Insert) :=
  access z.1.1 + effort z.1.1 z.1.2.1.1 (point z.1.2 (boundary z.1.1 z.1.2 z.2.1))

theorem paid_releaseAt (F : Type) [Field F] [DecidableEq F] :
    Paid F id releaseAt (fun z => (access z.1.1:ℝ)) := by
  have v := Fixed.var (F:=F) (X:=Delete)
  have b := Fixed.bit (F:=F) (X:=Delete) false
  exact paid_remove v.fst.fst v.fst.snd ((b.pair v.snd).pair (b.pair (b.pair (.num 0)))) id

theorem paid_placeAt (F : Type) [Field F] [DecidableEq F] :
    Paid F id placeAt (fun z => (placeCost z:ℝ)) := by
  let T := fun z : Insert => (placeCost z:ℝ)
  have v := Fixed.var (F:=F) (X:=Insert)
  have b := (paid_boundary v.fst.fst v.fst.snd v.snd.fst id).mono
    (U:=T) (fun z => Nat.cast_le.mpr (Nat.le_add_right ..))
  have m := Fixed.var (F:=F) (X:=Insert × Anchor)
  have u := m.fst.snd.snd
  have d := ((Fixed.bit true).pair u.fst).pair (u.snd.pair m.snd)
  have a := paid_add m.fst.fst.fst m.fst.fst.snd d
    (fun z : Insert => (z,boundary z.1.1 z.1.2 z.2.1))
  exact (Paid.input.pair b).seq (a.mono (fun z =>
    Nat.cast_le.mpr (Nat.le_add_left _ (access z.1.1))))

end NR53.OrderTree.Log
