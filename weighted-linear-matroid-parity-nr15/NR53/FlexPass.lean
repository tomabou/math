import NR53.FlexModify
import NR53.FlexChange

/-! A choice based only on the stored size flag suffices for every step, including a zero entry. No decision on a complete vector is made. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Held.Online.Flex
open Finset Sweep
open Windows.Pending (span)
variable {F X : Type} [Field F] [DecidableEq F]
  {n m k i j h r s t w l : ℕ} {B A : Grid F}
  {b o : Bool} {z y : Frame F} {d e : Offset F} {v : F} {q : Command F}
  {p u : Mem ℕ} {g : Mem Bool} {a : Ray F}

theorem Holds.one (h : Holds n m p z) (c : Classes n p) (a : Flags n p g)
    (l : Using n p d) (f : FixedSources (span m n b) d) (x : i < span m n b) :
    Admits z (choose t b i (d i) (g i)) ∧
    Holds n m p (update z (choose t b i (d i) (g i))) := by
  have r := x.trans_le (h.small b)
  by_cases e : (d i).2 = 0
  · have y : choose t b i (d i) (g i) = idleAt F t b := by
      simp [choose,instr,e]
    rw [y]
    exact ⟨idle_valid h.nonempty,h⟩
  have y := l i r e
  have u := f.inside _ x
  have w := f.pivot _ x
  rw [y] at u w
  have v : i ≠ p i := fun j => e ((congrArg (fun k => (d k).2) j).trans w)
  have q : d i = (p i,(d i).2) := Prod.ext y rfl
  by_cases j : g i = true
  · rw [choose,ite_eq_left j,q]
    exact h.center c x u v ((a _ r).mp j)
  rw [choose,ite_eq_right j,ite_eq_right e,y]
  exact h.pair c x u v (mt (a _ r).mpr j)

theorem Holds.transfer {p' : Mem ℕ} (x : Holds n m p z) (e : y.1 = z.1)
    (h : ∀ b, ∀ i < width z b, At n p' (span m n b) i (side y b i)) : Holds n m p' y := by
  refine ⟨x.pos,x.sub,by rw [e];exact x.rows,by rw [e];exact x.cols,?_⟩
  intro b i l
  rw [width,e] at l
  exact h _ _ l

/-! Any pair of valid sets of sources sharing the same partition gives an admissible tape. The partition invariant is preserved at each step. -/
section

structure Kept (n m : ℕ) (p : Mem ℕ) (Q : Tape F) (z : Frame F) (k : ℕ) : Prop where
  valid : Valid Q z k
  final : Holds n m p (frames Q z k)

variable {Q S : Tape F}

theorem Kept.join (l : Kept n m p Q z k) (e : Kept n m p S (frames Q z k) j) :
    Kept n m p (stitch Q k S) z (k+j) :=
  ⟨l.valid.join e.valid,by rw [second_frames];exact e.final⟩

theorem Holds.pass (h : Holds n m p z) (c : Classes n p) (a : Flags n p g)
    (l : Using n p d) (f : FixedSources (span m n b) d) (e : k ≤ span m n b) :
    Kept n m p (single t b d g) z k := by
  induction k with
  | zero => exact ⟨fun _ i => (Nat.not_lt_zero _ i).elim,h⟩
  | succ k ih =>
    have j := ih (by omega)
    have u := j.final.one (t:=t) c a l f e
    refine ⟨?_,u.2⟩
    intro i y
    by_cases r : i = k
    · subst i;exact u.1
    exact j.valid _ (by omega)

theorem Holds.both (h : Holds n m p z) (c : Classes n p) (a : Flags n p g)
    (l : Using n p d) (f : FixedSources m d) (v : FixedSources n d) :
    Kept n m p (two t m d g) z (m+n) := by
  have y := h.pass (t:=t) (k:=m) (b:=true) c a l f le_rfl
  exact y.join (y.final.pass (b:=false) c a l v le_rfl)

end

/-! Full and pair transfers are neutral on the explicit table. Their effect on the two direction arrays is exactly to reset the selected entries to unit axes. -/
section

def send (F : Type) [Field F] (t : ℕ) (b o : Bool) (r : ℕ) (u : Mem Bool) : Command F :=
  word t 0 b o r 0 0 ((0,0),0,0) u

def releasePair (F : Type) [Field F] (t : ℕ) (b : Bool) (i j : ℕ) : Command F :=
  plain t 1 b i j 0

def Neutral (q : Command F) := tag q ≠ 2 ∧ tag q ≠ 3
def Clears (q : Command F) (b : Bool) (i : ℕ) :=
  dir q = b ∧ ((tag q = 0 ∧ marks q i = true) ∨ (tag q = 1 ∧ (first q = i ∨ second q = i)))

theorem unchanged (h : Neutral q) : explicit B q = B := by simp [explicit,h.1,h.2]

theorem send_ok (u : Single z b i g) : Admits z (send F t b o i g) :=
  ⟨fun _ => u,by simp [send,word,tag],by simp [send,word,tag],by simp [send,word,tag],
    by simp [send,word,tag],by simp [send,word,tag],by simp [send,word,tag],
    by simp [send,word,tag],by simp [send,word,tag],by simp [send,word,tag]⟩

theorem free_ok (u : Apart z b i j) : Admits z (releasePair F t b i j) :=
  ⟨by simp [releasePair,plain,word,tag],fun _ => u,by simp [releasePair,plain,word,tag],
    by simp [releasePair,plain,word,tag],by simp [releasePair,plain,word,tag],
    by simp [releasePair,plain,word,tag],by simp [releasePair,plain,word,tag],
    by simp [releasePair,plain,word,tag],by simp [releasePair,plain,word,tag],
    by simp [releasePair,plain,word,tag]⟩

open Classical in
theorem neutral_side (a : Neutral q) (e : i < width z b) :
    side (update z q) b i = if Clears q b i then site i else side z b i := by
  by_cases y : dir q = b
  · subst b
    by_cases u : tag q = 0
    · have h : side (release z (dir q) (family q) (first q) (marks q)) (dir q) =
          cleared (width z (dir q)) (side z (dir q)) (marks q) := by
        generalize dir q = b
        cases b <;> rfl
      simp [update,u,h,cleared,tab_in _ _ e,Clears]
    by_cases l : tag q = 1
    · have h : side (peel z (dir q) (first q) (second q)) (dir q) =
          clearPair (side z (dir q)) (first q) (second q) := by
        generalize dir q = b
        cases b <;> rfl
      rw [show update z q = peel z (dir q) (first q) (second q) by simp [update,l],h,clearPair]
      simp only [Clears,l]
      by_cases j : i = second q
      · subst i;simp [store_same]
      rw [store_other _ _ j]
      by_cases r : i = first q
      · subst i;simp [store_same]
      simp [store_other _ _ r,Ne.symm j,Ne.symm r]
    simp [update,u,l,a.1,a.2,Clears]
  · rw [ite_eq_right (mt And.left y : ¬Clears q b i)]
    simp [update,a.1,a.2]
    generalize dir q = c at y ⊢
    cases b <;> cases c <;> first | contradiction | split_ifs <;> rfl

theorem Holds.reset (v : Holds n m p z) (a : Neutral q) : Holds n m p (update z q) := by
  apply v.transfer dim
  intro b i h
  rw [neutral_side a h]
  split
  · exact site_at
  exact v.charts _ _ h

end

/-! Neutral blocks can be interleaved in either direction. Once an axis has been reset, further neutral instructions cannot leave it with a non-unit direction. -/
section
variable {Q S : Tape F}

structure Transfer (n m : ℕ) (p : Mem ℕ) (Q : Tape F) (k : ℕ) : Prop where
  quiet : ∀ i < k, Neutral (Q i)
  safe : ∀ {z}, Holds n m p z → ∀ i < k, Admits z (Q i)

theorem Transfer.join (a : Transfer n m p Q k) (e : Transfer n m p S j) :
    Transfer n m p (stitch Q k S) (k+j) := by
  constructor
  · intro i h
    unfold stitch
    split
    next g => exact a.quiet _ g
    exact e.quiet _ (by omega)
  intro z t i h
  unfold stitch
  split
  next g => exact a.safe t _ g
  exact e.safe t _ (by omega)

theorem Transfer.prefix (a : Transfer n m p Q k) (l : j ≤ k) : Transfer n m p Q j :=
  ⟨fun i t => a.quiet i (t.trans_le l),fun v i t => a.safe v i (t.trans_le l)⟩

theorem Transfer.kept (a : Transfer n m p Q k) (v : Holds n m p z) :
    Kept n m p Q z k := by
  induction k with
  | zero => exact ⟨fun _ e => (Nat.not_lt_zero _ e).elim,v⟩
  | succ k ih =>
    have t := ih (a.prefix (Nat.le_succ k))
    refine ⟨?_,t.final.reset (a.quiet k (Nat.lt_succ_self _))⟩
    intro i h
    by_cases e : i = k
    · subst i;exact a.safe t.final _ h
    exact t.valid _ (by omega)

theorem Transfer.values (a : Transfer n m p Q k) : Sweep.values Q B k = B := by
  induction k with
  | zero => rfl
  | succ k ih => rw [values_step,unchanged (a.quiet _ (Nat.lt_succ_self _)),ih (a.prefix (Nat.le_succ _))]

theorem Transfer.clears (a : Transfer n m p Q k) (e : i < width z b)
    (l : ∃ j < k, Clears (Q j) b i) : side (frames Q z k) b i = site i := by
  induction k with
  | zero => obtain ⟨j,h,_⟩ := l;omega
  | succ k ih =>
    rw [frames_step,neutral_side (a.quiet k (Nat.lt_succ_self _)) (by rw [width,shape];exact e)]
    split
    · rfl
    next h =>
      obtain ⟨j,u,t⟩ := l
      have v : j ≠ k := fun q => h (q ▸ t)
      exact ih (a.prefix (Nat.le_succ _)) ⟨j,by omega,t⟩

theorem Transfer.side (a : Transfer n m p Q k) (e : i < width z b) :
    Held.side (frames Q z k) b i = site i ∨ Held.side (frames Q z k) b i = Held.side z b i := by
  induction k with
  | zero => exact Or.inr rfl
  | succ k ih =>
    rw [frames_step,neutral_side (a.quiet k (Nat.lt_succ_self _)) (by rw [width,shape];exact e)]
    split
    · exact Or.inl rfl
    exact ih (a.prefix (Nat.le_succ k))

end

/-! Comparison of adjacent partitions. A held direction may be inherited by the next partition when a large class keeps its pivot or an ordinary pair stays isolated. -/
section
variable {Q : Tape F}

theorem Classes.pair_set (c : Classes n p) (x : i < n) (e : i ≠ 0) (a : ¬Large n p i) :
    ∃ j < n, p j = p i ∧ j ≠ p i ∧ group n p i = {p i,j} := by
  obtain ⟨j,r,v,y⟩ := c.mate _ x e
  have d := c.fixed _ x
  refine ⟨j,r,v,y,?_⟩
  apply Subset.antisymm
  · intro k b
    obtain ⟨k₁,k₂⟩ := member.mp b
    have f := at_most_two (mt (large_congr d).mp a) (c.bound _ x) r
      (v.trans d.symm) y k₁ (k₂.trans d.symm)
    simpa only [mem_insert,mem_singleton] using f
  exact insert_subset_iff.mpr ⟨member.mpr ⟨c.bound _ x,d⟩,
    singleton_subset_iff.mpr (member.mpr ⟨r,v⟩)⟩

theorem Refines.equal_small (a : Refines n p u) (c : Classes n p) (l : i < n)
    (e : i ≠ 0) (h : ¬ Large n u i) : group n p i = group n u i := by
  obtain ⟨j,_,_,y,v⟩ := c.pair_set l e (mt (a.large l) h)
  refine eq_of_subset_of_card_le (a.group_sub l) ?_
  rw [v,card_pair y.symm]
  exact not_lt.mp h

theorem Classes.source_set (c : Classes n p) (l : 0 < n) : group n p 0 = {0} := by
  ext i
  rw [member,mem_singleton]
  exact ⟨fun z => by_contra (fun q => c.real _ z.1 q (z.2.trans c.origin)),
    fun z => by subst i;exact ⟨l,rfl⟩⟩

def Common (n : ℕ) (p u : Mem ℕ) (i : ℕ) :=
  (Large n p i ∧ Large n u i ∧ p i = u i) ∨
  (¬Large n p i ∧ ¬Large n u i ∧ group n p i = group n u i)

theorem Common.symm (e : Common n p u i) : Common n u p i :=
  e.imp (fun q => ⟨q.2.1,q.1,q.2.2.symm⟩) (fun q => ⟨q.2.1,q.1,q.2.2.symm⟩)

theorem Refines.persists (a : Refines n p u) (c : Classes n p) (v : Classes n u)
    (l : i < n) (h : ¬ Large n u i) : Common n p u i := by
  refine Or.inr ⟨mt (a.large l) h,h,?_⟩
  by_cases e : i = 0
  · subst i;rw [c.source_set l,v.source_set l]
  exact a.equal_small c l e h

theorem At.retain (v : Classes n u) (y : At n p w i a) (h : Common n p u i)
    (e : w ≤ n) : At n u w i a := by
  by_cases b : i < w
  · rcases h with ⟨f,_,k⟩|⟨_,d,g⟩
    · have l := y.clustered f
      rw [k] at l
      have r (t : u i = i) : a = site i := y.root f (k.trans t)
      refine ⟨y.padding,y.fits,?_,fun _ => l,fun _ => r⟩
      rcases l with h|h
      · rw [h];exact ⟨rfl,rfl⟩
      rw [h];exact ⟨rfl,v.fixed _ (b.trans_le e)⟩
    · have q (j : ℕ) (l : j < w) (s : p j = p i) : u j = u i := by
        have m : j ∈ group n p i := member.mpr ⟨l.trans_le e,s⟩
        rw [g] at m
        exact (member.mp m).2
      exact ⟨y.padding,y.fits,⟨q _ (y.fits b).1 y.members.1,q _ (y.fits b).2 y.members.2⟩,
        fun z => (d z).elim,fun z => (d z).elim⟩
  rw [y.padding (le_of_not_gt b)]
  exact site_at

theorem Transfer.rebase (a : Transfer n m p Q k) (v : Classes n u) (h : Holds n m p z)
    (e : ∀ b, ∀ i < span m n b, ¬Common n p u i →
      Held.side z b i = site i ∨ ∃ j < k, Clears (Q j) b i) :
    Holds n m u (frames Q z k) := by
  apply h.transfer shape
  intro b i t
  rcases a.side t with q|q
  · rw [q];exact site_at
  rw [q]
  have r := h.charts _ _ t
  by_cases g : Common n p u i
  · exact r.retain v g (h.small b)
  by_cases l : i < span m n b
  · have x := (e b i l g).elim id (fun s => q.symm.trans (a.clears t s))
    rw [x];exact site_at
  rw [r.padding (le_of_not_gt l)];exact site_at

end

end NR53.Held.Online.Flex
