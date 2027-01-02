import NR53.SparseKeysDigits
import NR53.SparseKeysRun

/-! Accumulate just the first occurrence of every key using a sparse flag array. -/
set_option autoImplicit false
noncomputable section
namespace NR53.SparseKeys
open Finset Heavy.Group
variable {n m i j k l r t : ℕ} {x : Series} {y : Packet}
  {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}

abbrev Registry := Series × Mem Bool

def save (r : Registry) (i : ℕ) : Registry :=
  if r.2 i then r else ((r.1.1+1,store r.1.2 r.1.1 i),store r.2 i true)

def build (a : Mem ℕ) : ℕ → Registry
  | 0 => ((0,fun _ => 0),fun _ => false)
  | k+1 => save (build a k) (a k)

def members (x : Series) := (range x.1).image x.2
def compress (x : Series) := (build x.2 x.1).1

structure Represents (s : Finset ℕ) (x : Series) : Prop where
  count : x.1 = s.card
  values : members x = s

theorem append (x : Series) (i : ℕ) :
    members (x.1+1,store x.2 x.1 i) = insert i (members x) := by
  simp only [members,range_add_one,image_insert,store_same]
  exact congrArg (insert i) (image_congr (fun _ h => store_other _ _ (mem_range.mp h).ne))

theorem valid (a : Mem ℕ) (k : ℕ) :
    Represents (members (k,a)) (build a k).1 ∧
    ∀ i, (build a k).2 i = true ↔ i ∈ members (k,a) := by
  induction k with
  | zero =>
    simp [build,members]
    exact ⟨rfl,by simp [members]⟩
  | succ k ih =>
    have d : members (k+1,a) = insert (a k) (members (k,a)) := by
      simp only [members,range_add_one,image_insert]
    rw [build,d,save]
    split
    next g =>
      rw [insert_eq_of_mem ((ih.2 _).mp g)]
      exact ih
    next g =>
      have u := mt (ih.2 _).mpr g
      refine ⟨⟨?_,(append _ _).trans (congrArg _ ih.1.values)⟩,fun j => ?_⟩
      · rw [card_insert_of_notMem u,← ih.1.count]
      rw [mem_insert]
      by_cases t : j = a k
      · simp [t]
      simpa [store,t] using ih.2 j

theorem parsed (x : Series) : Represents (members x) (compress x) :=
  (valid _ _).1

theorem shrink (x : Series) : (compress x).1 ≤ x.1 :=
  (parsed x).count.trans_le (card_image_le.trans (card_range _).le)

/-! The distinct-key bag costs one array lookup and at most two writes per element. Reordering works for empty input too. -/
def normalize (y : Packet) := ordered (y.1,compress y.2)

theorem paid_compress (a : I → Series) (b : Budget T) (u : ∀ i, ((a i).1:ℝ) ≤ T i) :
    Paid F a (fun i => compress (a i)) T := by
  let X := ((Series × ℕ) × Registry)
  have v := Fixed.var (X:=X) (F:=F)
  have g := v.fst.fst.snd.get v.fst.snd
  have w := v.snd.fst.fst
  have f := ((w.inc (.num 1)).pair (v.snd.fst.snd.put w g)).pair
    (v.snd.snd.put g (.bit true))
  have p : Fixed F (fun i : X => save i.2 (i.1.1.2 i.1.2)) :=
    (v.snd.snd.get g).branch v.snd f
  have e := (Fixed.var (F:=F) (X:=Series)).fst.payScan
    (((Fixed.num 0).pair (Fixed.num 0).empty).pair (Fixed.bit false).empty) p a b u
  have d (a : Mem ℕ) (k : ℕ) :
      scan ((0,fun _ => 0),fun _ => false) (fun i s => save s (a i)) k = build a k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change save _ _ = _
      exact congrArg (fun s => save s (a k)) ih
  exact e.fst.congr fun i => congrArg Prod.fst (d (a i).2 (a i).1)

theorem paid_ordered (a : I → Packet) (h : ∀ i, (sortCost (a i).1 (a i).2.1:ℝ) ≤ T i) :
    Paid F a (fun i => ordered (a i)) T := by
  have u (i) := (Nat.cast_le (α:=ℝ) |>.mpr (cost_min (a i).1 (a i).2.1)).trans (h i)
  have b : Budget T := fun i => (Nat.one_le_cast.mpr (by omega)).trans (u i)
  have y := Paid.input (a:=a) (F:=F) (T:=T)
  have p := y.snd.fst.pair ((paid_ranks a h).pair y.snd.snd)
  exact y.snd.fst.pair (p.seq (paid_keys _ b (fun i =>
    (Nat.cast_le.mpr (Nat.le_add_right _ _)).trans (u i))))

theorem paid_normalize (a : I → Packet) (h : ∀ i, (sortCost (a i).1 (a i).2.1:ℝ) ≤ T i) :
    Paid F a (fun i => normalize (a i)) T := by
  have u (i) := (Nat.cast_le (α:=ℝ) |>.mpr (cost_min (a i).1 (a i).2.1)).trans (h i)
  have b : Budget T := fun i => (Nat.one_le_cast.mpr (by omega)).trans (u i)
  have y := Paid.input (a:=a) (F:=F) (T:=T)
  have p := y.fst.pair (y.snd.seq (paid_compress _ b
    (fun i => (Nat.cast_le.mpr (Nat.le_add_right _ _)).trans (u i))))
  exact p.seq (paid_ordered _ (fun i =>
    (Nat.cast_le.mpr (Nat.mul_le_mul_left (depth (a i).1)
      (Nat.add_le_add_right (shrink _) 2))).trans (h i)))

/-! Sorted keys agree address by address with the canonical finite-set stream. -/
section
open Phys.Uncut.Timeline.Track

section
variable {S : Finset ℕ}

theorem Represents.one (h : Represents S x) (e : i < x.1) : x.2 i ∈ S := by
  rw [← h.values]
  exact mem_image_of_mem _ (mem_range.mpr e)

theorem Represents.separate (h : Represents S x) :
    Set.InjOn x.2 (↑(range x.1) : Set ℕ) := by
  apply card_image_iff.mp
  rw [card_range]
  exact (congrArg card h.values).trans h.count.symm

theorem Represents.arranged (h : Represents S y.2) :
    Represents S (ordered y) := by
  refine ⟨h.count,?_⟩
  ext i
  constructor
  · intro p
    obtain ⟨k,g,rfl⟩ := mem_image.mp p
    obtain ⟨j,u,rfl⟩ := rank_onto y (mem_range.mp g)
    rw [ordered_at u]
    exact h.one u
  rw [← h.values]
  intro p
  obtain ⟨k,g,rfl⟩ := mem_image.mp p
  exact mem_image.mpr ⟨_,mem_range.mpr ((rank_perm y).2 _ (mem_range.mp g)),ordered_at (mem_range.mp g)⟩

theorem Represents.strict (h : Represents S y.2) (u : ∀ i ∈ S, i < y.1)
    (l : i < j) (r : j < S.card) : (ordered y).2 i < (ordered y).2 j := by
  rw [← h.count] at r
  obtain ⟨a,v,rfl⟩ := rank_onto y (l.trans r)
  obtain ⟨b,w,rfl⟩ := rank_onto y r
  rw [ordered_at v,ordered_at w]
  rcases lt_trichotomy (y.2.2 a) (y.2.2 b) with z|z|z
  · exact z
  · have d := h.separate (mem_range.mpr v) (mem_range.mpr w) z
    exact (l.ne (congrArg _ d)).elim
  have e : Bounded y.1 y.2 := fun _ t => u _ (h.one t)
  exact (l.not_ge (rank_before e w v z).le).elim

theorem Represents.point (h : Represents S y.2) (u : ∀ i ∈ S, i < y.1)
    (b : j < S.card) (t : ℕ) : (ordered y).2 j = pointAt S t j := by
  let f := fun i : Fin S.card => (ordered y).2 i.val
  have m : StrictMono f := fun _ b k => h.strict u k b.isLt
  have q := orderEmbOfFin_unique (s:=S) rfl
    (fun i => h.arranged.one (i.isLt.trans_eq h.arranged.count.symm)) m
  rw [pointAt,dite_eq_left b]
  exact congrFun q ⟨j,b⟩

end

/-! A deterministic sorting routine for unordered key lists, including repeated entries. Work grows linearly with list length per binary digit. -/
theorem normalize_spec (y : Packet) (u : Bounded y.1 y.2) :
    (normalize y).1 = (members y.2).card ∧
    ∀ j < (members y.2).card, ∀ t, (normalize y).2 j = pointAt (members y.2) t j := by
  have h : Represents (members y.2) ((y.1,compress y.2) : Packet).2 := parsed y.2
  have b : ∀ i ∈ members y.2, i < y.1 := by
    intro i a
    obtain ⟨j,b,rfl⟩ := mem_image.mp a
    exact u j (mem_range.mp b)
  exact ⟨(parsed y.2).count,fun _ l t => Represents.point (y:=(y.1,compress y.2)) h b l t⟩

end

end NR53.SparseKeys
