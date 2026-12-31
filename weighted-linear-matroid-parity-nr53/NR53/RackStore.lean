import NR53.BriarLists
import NR53.ReserveCost

/-! Dense mutable lists with a reverse position table. Deletion substitutes the last element. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Strand
open Front OrderTree Splice Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ} {d : Ids}
variable {H : ℕ} {a : Strip F} {b : Fin n → Fin n} {l₁ : Union.Links}
open Skew.Hubs.Strand
variable {Y : Type} {r : I → X} {A : I → Strip F} {D : I → Ids}
  {K : I → ℕ} {V : I → Links} {L : I → Union.Links} {U : I → ℝ}
  {B : I → Mem ℕ} {C : I → Mem ℕ} {Z : I → Display F}
open Front.Look Scope Reserve.Panel
variable {G : I → Front.Data F} {P : I → Tablet F} {W : I → ℕ}
  {Q : I → Front.Card F} {J : I → ℕ} {Ω : I → Scope.Plate F}
open NR53.OrderTree.Log.Renew
variable {p : Cue.Pool} {q : I → Cue.Pool} {S : I → Surface F} {m₀ n₀ : I → ℕ}
variable {M : I → Splice.Manual F} {V₀ : I → Mem Recall.Label} {A₀ : I → Reserve.Header}
  {W₀ : I → Bool}
variable {file : Reserve.Shelf} {loc : Mem ℕ} {u v t₁ K₀ K₁ : ℕ} {Q₀ : Reserve.Index}
open Reserve.Bundle Classical

section

abbrev Bin := Reserve.Shelf × Mem ℕ
def seated (a : Bin) :=
  (∀ j < a.1.1.1, a.2 (a.1.1.2 j) = j) ∧ ∀ j, a.1.2 j = true ↔ hit a.1 j

def lastItem (a : Bin) := a.1.1.2 (a.1.1.1-1)

def snip (a : Bin) (k : ℕ) : Bin :=
  (((a.1.1.1-1,store a.1.1.2 (a.2 k) (lastItem a)),store a.1.2 k false),
    store a.2 (lastItem a) (a.2 k))

def enclose (a : Bin) (k : ℕ) : Bin :=
  ((pushId k a.1.1,store a.1.2 k true),store a.2 k a.1.1.1)

variable {b₀ : Bin}

theorem seated.exact (a : seated b₀) : Reserve.Exact b₀.1 := by
  refine ⟨fun i b j d z => ?_,a.2⟩
  rw [← a.1 _ b,z,a.1 _ d]

theorem seated.lookup (a : seated b₀) (e : hit b₀.1 k) :
    b₀.2 k < b₀.1.1.1 ∧ b₀.1.1.2 (b₀.2 k) = k := by
  obtain ⟨i,h,rfl⟩ := e
  rw [a.1 _ h]
  exact ⟨h,rfl⟩

theorem seated.putNew (a : seated b₀) (e : ¬hit b₀.1 k) : seated (enclose b₀ k) := by
  constructor
  · intro j l
    change j < b₀.1.1.1+1 at l
    change store b₀.2 k b₀.1.1.1 (store b₀.1.1.2 b₀.1.1.1 k j) = j
    by_cases h : j = b₀.1.1.1
    · rw [h,store_same,store_same]
    have t : j < b₀.1.1.1 := by omega
    rw [store_other _ _ h,store_other _ _ (fun z => e ⟨_,t,z⟩),a.1 _ t]
  · have q : (enclose b₀ k).1 = enter b₀.1 k :=
      (ite_eq_right (mt (a.2 _).mp e)).symm
    rw [q]
    exact (a.exact.enter k).2

end

/-! The removed item is the only membership change, including at the last slot. -/
section
variable {b₀ : Bin}

theorem seated.snip_hit (a : seated b₀) (e : hit b₀.1 k) (j : ℕ) :
    hit (snip b₀ k).1 j ↔ hit b₀.1 j ∧ j ≠ k := by
  obtain ⟨t,u⟩ := a.lookup e
  change (∃ i < b₀.1.1.1-1, store b₀.1.1.2 (b₀.2 k) (lastItem b₀) i = j) ↔ _
  constructor
  · rintro ⟨i,b,h⟩
    by_cases m : i = b₀.2 k
    · rw [m,store_same] at h
      have g : b₀.1.1.1-1 < b₀.1.1.1 := by omega
      refine ⟨⟨_,g,h⟩,fun z => ?_⟩
      have := a.exact.1 _ g _ t ((h.trans z).trans u.symm)
      omega
    rw [store_other _ _ m] at h
    have g : i < b₀.1.1.1 := by omega
    exact ⟨⟨_,g,h⟩,fun z => m (a.exact.1 _ g _ t ((h.trans z).trans u.symm))⟩
  rintro ⟨⟨i,b,h⟩,z⟩
  have m : i ≠ b₀.2 k := by rintro rfl;exact z (h.symm.trans u)
  by_cases g : i = b₀.1.1.1-1
  · exact ⟨b₀.2 k,by omega,by rw [store_same,lastItem,← g,h]⟩
  exact ⟨i,by omega,by rwa [store_other _ _ m]⟩

/-! The position table follows every moved item. Insertions and deletions are idempotent. -/
theorem seated.popped (a : seated b₀) (e : hit b₀.1 k) : seated (snip b₀ k) := by
  obtain ⟨t,u⟩ := a.lookup e
  have r : b₀.1.1.1-1 < b₀.1.1.1 := by omega
  constructor
  · intro j h
    change j < b₀.1.1.1-1 at h
    change store b₀.2 (lastItem b₀) (b₀.2 k)
      (store b₀.1.1.2 (b₀.2 k) (lastItem b₀) j) = j
    by_cases z : j = b₀.2 k
    · rw [z,store_same,store_same]
    have y : b₀.1.1.2 j ≠ lastItem b₀ :=
      fun w => h.ne (a.exact.1 _ (h.trans r) _ r w)
    rw [store_other _ _ z,store_other _ _ y,a.1 _ (h.trans r)]
  intro j
  rw [a.snip_hit e]
  change store b₀.1.2 k false j = true ↔ _
  by_cases z : j = k <;> simp [store,z,a.2]

def insertItem (a : Bin) (k : ℕ) := if a.1.2 k then a else enclose a k
def dropItem (a : Bin) (k : ℕ) := if a.1.2 k then snip a k else a

theorem seated.insert_ok (a : seated b₀) (k : ℕ) :
    seated (insertItem b₀ k) ∧ ∀ j, hit (insertItem b₀ k).1 j ↔ hit b₀.1 j ∨ j = k := by
  unfold insertItem
  split
  next h =>
    exact ⟨a,fun j => ⟨.inl,fun y => y.elim id (fun z => z.symm ▸ (a.2 _).mp h)⟩⟩
  next h => exact ⟨a.putNew (mt (a.2 _).mpr h),fun j => appended ..⟩

theorem seated.drop_ok (a : seated b₀) (k : ℕ) :
    seated (dropItem b₀ k) ∧ ∀ j, hit (dropItem b₀ k).1 j ↔ hit b₀.1 j ∧ j ≠ k := by
  unfold dropItem
  split
  next h =>
    have r := (a.2 _).mp h
    exact ⟨a.popped r,a.snip_hit r⟩
  next h =>
    exact ⟨a,fun j => ⟨fun z => ⟨z,fun t => h ((a.2 _).mpr (t ▸ z))⟩,And.left⟩⟩

end

/-! Read positions and the tail individually. The update uses a bounded number of primitive writes. -/
section
variable {B₀ : X → Bin} {n₀' : X → ℕ}

theorem fixed_snip (a : Fixed F B₀) (k : Fixed F n₀') :
    Fixed F (fun x => snip (B₀ x) (n₀' x)) := by
  have i := a.snd.get k
  have j := a.fst.fst.fst.dec (.num 1)
  have p := a.fst.fst.snd.get j
  exact ((j.pair (a.fst.fst.snd.put i p)).pair (a.fst.snd.put k (.bit false))).pair
    (a.snd.put p i)

theorem fixed_dropItem (a : Fixed F B₀) (k : Fixed F n₀') :
    Fixed F (fun x => dropItem (B₀ x) (n₀' x)) :=
  (a.fst.snd.get k).branch (fixed_snip a k) a

theorem fixed_insertItem (a : Fixed F B₀) (k : Fixed F n₀') :
    Fixed F (fun x => insertItem (B₀ x) (n₀' x)) :=
  (a.fst.snd.get k).branch a
    (((k.pushId a.fst.fst).pair (a.fst.snd.put k (.bit true))).pair
      (a.snd.put k a.fst.fst.fst))

end

/-! A bank of keyed dense lists and their reverse indices. The list directory is a projection. -/
section

abbrev Register := Reserve.Index × Mem (Mem ℕ)
def binAt (a : Register) (i : ℕ) : Bin := (a.1 i,a.2 i)
def editable (a : Register) := ∀ i, seated (binAt a i)
def blankRegister : Register := (Reserve.base,fun _ _ => 0)
def changeBin (a : Register) (i : ℕ) (b : Bin) : Register :=
  (store a.1 i b.1,store a.2 i b.2)
def changing (add : Bool) (b : Bin) (j : ℕ) :=
  if add then insertItem b j else dropItem b j
def markBin (add : Bool) (a : Register) (i j : ℕ) :=
  changeBin a i (changing add (binAt a i) j)
def updates (add : Bool) (a : Register) (f : ℕ → ℕ) (d : Ids) :=
  NR53.Tape.fold (fun z j => markBin add z (f j) j) a d

theorem blank_editable : editable blankRegister :=
  fun _ => ⟨fun _ b => False.elim (Nat.not_lt_zero _ b),blank_exact.2⟩

theorem bin_change (a : Register) (i : ℕ) (b : Bin) (k : ℕ) :
    binAt (changeBin a i b) k = if k = i then b else binAt a k := by
  by_cases h : k = i <;> simp [binAt,changeBin,store,h]

variable {a₀ : Register}
theorem editable.marked (e : editable a₀) (add : Bool) (i j : ℕ) :
    editable (markBin add a₀ i j) := by
  intro k
  rw [markBin,bin_change]
  split
  · cases add
    · exact ((e i).drop_ok j).1
    exact ((e i).insert_ok j).1
  exact e k

theorem editable.updated (e : editable a₀) (add : Bool) (f : ℕ → ℕ) (d : Ids) :
    editable (updates add a₀ f d) := by
  obtain ⟨n,y⟩ := d
  induction n with
  | zero => exact e
  | succ _ ih => exact ih.marked _ _ _

end

/-! Membership changes only at the queried key and address. -/
section
variable {a₀ : Register}

theorem editable.mark_hit (e : editable a₀) (add : Bool) (i j k l : ℕ) :
    hit ((markBin add a₀ i j).1 k) l ↔
      if add then hit (a₀.1 k) l ∨ l = j ∧ i = k else hit (a₀.1 k) l ∧ ¬(l = j ∧ i = k) := by
  change hit (binAt (changeBin a₀ i _) k).1 l ↔ _
  rw [bin_change]
  by_cases g : k = i
  · subst k
    cases add
    · simpa only [Bool.false_eq_true,and_true,↓reduceIte,ne_eq] using!
        ((e i).drop_ok j).2 l
    simpa only [↓reduceIte,and_true] using! ((e i).insert_ok j).2 l
  simp only [g,Ne.symm g,and_false,or_false,not_false_eq_true,and_true,↓reduceIte,ite_self]
  rfl

theorem editable.updates_hit (e : editable a₀) (add : Bool) (f : ℕ → ℕ)
    (d : Ids) (k l : ℕ) :
    hit ((updates add a₀ f d).1 k) l ↔
      if add then hit (a₀.1 k) l ∨ occurs d l ∧ f l = k
      else hit (a₀.1 k) l ∧ ¬(occurs d l ∧ f l = k) := by
  obtain ⟨n,y⟩ := d
  induction n with
  | zero => simp [updates,NR53.Tape.fold,scan,occurs]
  | succ n ih =>
    change hit ((markBin add (updates add a₀ f (n,y)) (f (y n)) (y n)).1 k) l ↔ _
    rw [(e.updated add f (n,y)).mark_hit]
    simp only [occurs,Nat.exists_lt_succ_right] at ih ⊢
    cases add <;> simp only [Bool.false_eq_true,↓reduceIte] at ih ⊢ <;> grind

end

end NR53.Reserve.Strand
