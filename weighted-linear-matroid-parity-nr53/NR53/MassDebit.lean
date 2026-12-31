import NR53.MassFull
import NR53.MassPairs
import NR53.FlexAgree

/-! Composable accounting for the issued tape. It counts the actual tags and direction bits. It allows changes of activity between two executions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Held.Online.Flex.Mass
open Finset Sweep
open Windows.Pending (span)
variable {F X : Type} [Field F] [DecidableEq F]
  {n m k i j h r s t w l : ℕ} {B A : Grid F}
  {b o : Bool} {z y : Frame F} {v : F} {q : Command F}
  {p u : Mem ℕ} {g : Mem Bool}
open Classical
variable {o₁ o₂ : Mem Bool} {S T : Finset ℕ}

section
variable {Q S : Tape F} {p' : Mem ℕ}

structure Debit (n m : ℕ) (p u : Mem ℕ) (g : Mem Bool) (Q : Tape F) (k : ℕ) : Prop where
  full : 2 * account n m u g + bulks Q k ≤ 2 * account n m p g
  each : ∀ b, coins n (span m n b) u g + localCount Q k b ≤ coins n (span m n b) p g

theorem Debit.join (x : Debit n m p u g Q k) (y : Debit n m u p' g S j) :
    Debit n m p p' g (stitch Q k S) (k+j) := by
  constructor
  · rw [bulks,hits_join]
    have a := x.full
    have d := y.full
    unfold bulks at a d
    omega
  intro b
  rw [localCount,hits_join]
  have a := x.each b
  have d := y.each b
  unfold localCount at a d
  omega

theorem Debit.transfer (x : Debit n m p u g S k) (a : Agrees Q S k) :
    Debit n m p u g Q k := by
  constructor
  · rw [a.bulks];exact x.full
  intro b
  rw [localCount,a.hits];exact x.each b

theorem unchanged_debit (h : ∀ i < k, 2 ≤ tag (Q i)) : Debit n m p p g Q k := by
  constructor
  · have e : bulks Q k = 0 := idle_hits _ (fun i x => by have := h i x;omega)
    rw [e,Nat.add_zero]
  intro b
  have e : localCount Q k b = 0 := idle_hits _ (fun i x w => by have := h i x;have := w.1;omega)
  rw [e,Nat.add_zero]

theorem merge_debit (a : Nested n m p u) (w : Wooded n m u) (v : Side n p u g true) :
    Debit n m p u g (sectionTape F t true n m p u) (n+n) := by
  have r (b : Bool) := pair_pay (F:=F) (t:=t) (b:=b) a.toCrossing v
  simp only [landing,basisOf, ↓reduceIte] at r
  refine ⟨?_,r⟩
  have h := a.merging w v
  have e := bulk_pay (F:=F) (t:=t) (o:=true) a
  omega

theorem open_debit (a : Nested n m p u) (w : Wooded n m u) (v : Side n p u g false) :
    Debit n m u p g (sectionTape F t false n m p u) (n+n) := by
  have r (b : Bool) := pair_pay (F:=F) (t:=t) (b:=b) a.toCrossing v
  simp only [landing,basisOf, ↓reduceIte, Bool.false_eq_true] at r
  refine ⟨?_,r⟩
  have h := a.opening w v
  have e := bulk_pay (F:=F) (t:=t) (o:=false) a
  omega

end

/-! A single stop coarsens the active part of the old partition and refines its complement. A released class on the second half already occurs on the initial side. -/
section
variable {v' p' : Mem ℕ} {Q S' : Tape F} {q' : Command F} {a d f : ℕ}

section

structure Bridge (n m : ℕ) (p u p' : Mem ℕ) (g : Mem Bool) : Prop where
  up : Crossing n m p u
  down : Crossing n m p' u
  left : Side n p u g true
  right : Side n p' u g false

theorem Side.witness (h : Side n p u g o) (c : Crossing n m p u)
    (z : i ∈ sends n m p u o) : g i = o := by
  obtain ⟨l,r⟩ := send_iff.mp z
  by_contra x
  cases o
  · change u i = i ∧ Large n u i ∧ ¬Retains n m p u i at r
    have w := rep_iff.mpr ⟨l,r.1⟩
    refine r.2.2 ⟨(h.same c x w l).mpr r.1,?_,fun j y => (h.same c x w (y.trans_le c.size)).mpr⟩
    rw [Large,h.group_same c x w]
    exact r.2.1
  change p i = i ∧ Large n p i ∧ u i ≠ i at r
  exact r.2.2 ((h.steady i l x).symm.trans r.1)

theorem Side.at_fine (h : Side n p u g o) (c : Crossing n m p u) (l : i < n) :
    g (p i) = g i := by
  rw [← h.uniform _ (c.fine.bound _ l),c.refines _ l,h.uniform i l]

theorem Side.carry (h : Side n p u g o) (a : i < n) (d : j < n)
    (v : g i ≠ o) (e : u j = u i) : p j = p i := by
  have k : g j = g i := by rw [← h.uniform _ d,e,h.uniform _ a]
  rw [h.steady i a v,h.steady j d (k ▸ v),e]

namespace Bridge
variable (x : Bridge n m p u p' g)
include x

theorem grow (a : i < n) (d : j < n) (v : g i = true) (e : p j = p i) : p' j = p' i := by
  refine x.right.carry a d (by simp [v]) ?_
  rw [← x.up.refines _ d,e,x.up.refines _ a]

theorem shrink (a : i < n) (d : j < n) (v : g i = false) (e : p' j = p' i) : p j = p i := by
  refine x.left.carry a d (by simp [v]) ?_
  rw [← x.down.refines _ d,e,x.down.refines _ a]

theorem release (e : i ∈ sends n m p' u false) (h : w ≤ n) :
    mask w u i = mask w p i := by
  obtain ⟨l,a⟩ := send_iff.mp e
  change u i = i ∧ _ at a
  have v := x.right.witness x.down e
  funext j
  rw [Bool.eq_iff_iff,mask_iff,mask_iff]
  apply and_congr_right
  intro d
  exact (x.left.same x.up (by simp [v]) (rep_iff.mpr ⟨l,a.1⟩) (d.trans_le h)).symm

end Bridge

end

/-! Recover the side, index and support of every bulk command from its position on the issued tape. -/
def offset (b : Bool) (n : ℕ) := if b then 0 else n

structure Point (n m : ℕ) (p : Mem ℕ) (g : Mem Bool) (q : Command F) : Prop where
  fit : first q < n
  color : g (first q) = family q
  read : marks q = mask (span m n (dir q)) p (first q)

def SectionInfo (n m : ℕ) (p : Mem ℕ) (g : Mem Bool) (t : ℕ) (o : Bool) (i : ℕ) (q : Command F) :=
  time q = t ∧ (tag q = 0 → family q = o ∧ i = offset (dir q) n + first q ∧ Point n m p g q)

theorem series_info (x : Crossing n m p u) (y : Side n p u g o)
    (e : ∀ i ∈ sends n m p u o, ∀ w ≤ n, mask w (basisOf p u o) i = mask w v' i)
    (l : i < n) :
    SectionInfo n m v' g t o (offset b n+i) (series F t b o n m p u i) := by
  obtain ⟨a,d,h⟩ := emitted (F:=F) (t:=t) (b:=b) (o:=o) x l
  refine ⟨a,?_⟩
  intro r
  rcases h with h|h|⟨_,z,_,f,k,w⟩
  · omega
  · have := h.1; omega
  refine ⟨f,by rw [d,k],?_⟩
  constructor
  · rwa [k]
  · rw [k,f];exact y.witness x z
  rw [k,d,w]
  exact e i z _ (by cases b;exact le_rfl;exact x.size)

theorem section_info (x : Crossing n m p u) (y : Side n p u g o)
    (e : ∀ i ∈ sends n m p u o, ∀ w ≤ n, mask w (basisOf p u o) i = mask w v' i)
    (l : i < n+n) :
    SectionInfo n m v' g t o i (sectionTape F t o n m p u i) := by
  rw [sectionTape,stitch]
  split
  · next h => simpa only [offset,↓reduceIte,zero_add] using
      series_info (F:=F) (t:=t) (b:=true) x y e h
  next h =>
    simpa only [offset,Bool.false_eq_true,↓reduceIte,Nat.add_sub_of_le (Nat.le_of_not_gt h)] using
      series_info (F:=F) (t:=t) (b:=false) (i:=i-n) x y e (by omega)

def Recorded (n m : ℕ) (p : Mem ℕ) (g : Mem Bool) (t d i : ℕ) (q : Command F) :=
  time q = t ∧ (tag q = 0 → i = offset (family q) d + (offset (dir q) n + first q) ∧ Point n m p g q)

theorem SectionInfo.before (a : SectionInfo n m p g t true i q) :
    Recorded n m p g t d i q :=
  ⟨a.1,fun h => by
    obtain ⟨y,v,w⟩ := a.2 h
    exact ⟨by rw [y,show offset true d = 0 by rfl,zero_add,v],w⟩⟩

theorem SectionInfo.after (a : SectionInfo n m p g t false i q) :
    Recorded n m p g t d (d+i) q :=
  ⟨a.1,fun h => by
    obtain ⟨y,v,w⟩ := a.2 h
    exact ⟨by rw [y,v];rfl,w⟩⟩

theorem no_record (a : time q = t ∧ 2 ≤ tag q) : Recorded n m p g t d i q :=
  ⟨a.1,fun h => False.elim (by have := a.2;omega)⟩

/-! Transport the assertion about a later support backwards through an arbitrary prefix. Early growing classes remain together. Late receding classes were together at all earlier times. -/
structure Cone (m n : ℕ) (p : Mem ℕ) (g : Mem Bool) (q : Command F) : Prop where
  bound : ∀ i, marks q i = true → i < span m n (dir q)
  grow : ∀ i, marks q i = true → family q = true → g i = true →
    ∀ j < span m n (dir q), p j = p i → marks q j = true
  rest : ∀ i, marks q i = true → family q = false → g i = false
  shrink : ∀ i, marks q i = true → family q = false → ∀ j, marks q j = true → p j = p i

theorem small_span (x : m ≤ n) (b : Bool) : span m n b ≤ n := by
  cases b;exact le_rfl;exact x

theorem Point.on_axis (h : Point n m p g q) :
    marks q i = true ↔ i < span m n (dir q) ∧ p i = first q := by rw [h.read,mask_iff]

theorem Point.colored (h : Point n m p g q) (x : Bridge n m p u p' g) (y : marks q i = true) :
    g i = family q := by
  obtain ⟨l,e⟩ := h.on_axis.mp y
  rw [← x.left.at_fine x.up (l.trans_le (small_span x.up.size _)),e,h.color]

theorem Later.earlier (a : Later n o₁ g) (l : i < n) (e : g i = false) : o₁ i = false := by
  cases v : o₁ i with
  | false => rfl
  | true => exact Bool.noConfusion ((a i l v).symm.trans e)

theorem Point.cone (h : Point n m p g q) (x : Bridge n m p u p' g) (a : Later n o₁ g) :
    Cone m n p o₁ q := by
  refine ⟨fun _ v => (h.on_axis.mp v).1,?_,?_,?_⟩
  · intro i v _ _ j l e
    exact h.on_axis.mpr ⟨l,e.trans (h.on_axis.mp v).2⟩
  · intro i v r
    exact a.earlier ((h.on_axis.mp v).1.trans_le (small_span x.up.size _)) ((h.colored x v).trans r)
  intro i e _ j y
  exact (h.on_axis.mp y).2.trans (h.on_axis.mp e).2.symm

theorem Cone.back (h : Cone m n p' g q) (x : Bridge n m p u p' g) (a : Later n o₁ g) :
    Cone m n p o₁ q := by
  have r i (v : marks q i = true) := (h.bound i v).trans_le (small_span x.up.size _)
  refine ⟨h.bound,?_,?_,?_⟩
  · intro i v y b j s e
    have k := a _ (r i v) b
    exact h.grow i v y k j s (x.grow (r i v) (s.trans_le (small_span x.up.size _)) k e)
  · intro i e f
    exact a.earlier (r i e) (h.rest i e f)
  intro i e f j y
  exact x.shrink (r i e) (r j y) (h.rest i e f) (h.shrink i e f j y)

/-! Overlapping supports from different stops in one family are nested. At a fixed time a given index occurs in at most one mask of a given side and family. -/
def Like (q q' : Command F) :=
  tag q = 0 ∧ tag q' = 0 ∧ dir q = dir q' ∧ family q = family q'

def Overlap (q q' : Command F) := ∃ i, marks q i = true ∧ marks q' i = true

def Chainable (q q' : Command F) :=
  (∀ j, marks q j = true → marks q' j = true) ∨ (∀ j, marks q' j = true → marks q j = true)

def Compare (q q' : Command F) :=
  time q ≤ time q' ∧ (Like q q' → Overlap q q' → time q < time q' ∧ Chainable q q')

theorem Point.compare (a : Point n m p g q) (x : Bridge n m p u p' g)
    (d : Cone m n p' g q') (r : Like q q') (h : Overlap q q') : Chainable q q' := by
  obtain ⟨i,k,s⟩ := h
  obtain ⟨l,f⟩ := a.on_axis.mp k
  have v := a.colored x k
  have y := l.trans_le (small_span x.up.size _)
  cases e : family q' with
  | true =>
    left
    intro j c
    obtain ⟨j₀,j₁⟩ := a.on_axis.mp c
    have m := (v.trans r.2.2.2).trans e
    exact d.grow i s e m j (by rw [← r.2.2.1];exact j₀)
      (x.grow y (j₀.trans_le (small_span x.up.size _)) m (j₁.trans f.symm))
  | false =>
    right
    intro j c
    have j₀ := d.bound j c
    refine a.on_axis.mpr ⟨by rw [r.2.2.1];exact j₀,?_⟩
    exact (x.shrink y (j₀.trans_le (small_span x.up.size _))
      (d.rest i s e) (d.shrink i s e j c)).trans f

theorem Recorded.compare (a : Recorded n m p g t d i q)
    (z : Recorded n m p g t d j q') (l : i < j) : Compare q q' := by
  refine ⟨a.1.trans_le z.1.symm.le,?_⟩
  rintro ⟨u,v,b,o⟩ ⟨r,k,w⟩
  obtain ⟨f,h⟩ := a.2 u
  obtain ⟨y,x⟩ := z.2 v
  have c := (h.on_axis.mp k).2.symm.trans (x.on_axis.mp w).2
  rw [o,b,c,← y] at f
  exact (Nat.ne_of_lt l f).elim

theorem Compare.related (a : Compare q q') (r : Like q q') (w : ℕ) :
    Windows.Pending.related w (marks q) (marks q') := by
  by_cases h : Overlap q q'
  · rcases (a.2 r h).2 with f|f
    · left
      intro i e
      obtain ⟨l,v⟩ := Windows.mem_group.mp e
      exact Windows.mem_group.mpr ⟨l,f i v⟩
    right;left
    intro i e
    obtain ⟨l,v⟩ := Windows.mem_group.mp e
    exact Windows.mem_group.mpr ⟨l,f i v⟩
  right;right
  exact disjoint_left.mpr fun {i} e f => h ⟨i,(Windows.mem_group.mp e).2,(Windows.mem_group.mp f).2⟩

end

end NR53.Held.Online.Flex.Mass
