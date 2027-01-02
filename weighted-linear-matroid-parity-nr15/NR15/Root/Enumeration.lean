import NR15.Root.Ascent

/-! Duplicate-free arrays and inverse ranks. A deletion swaps an
arbitrary entry with the final one and therefore takes constant time. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS
open NR53 NR15.Run Finset RangeCheck
variable {F : Type} [Field F] [DecidableEq F]
  {x : Stack} {i j n : ℕ} {S : Finset ℕ}

namespace Stack

def Lists (x : Stack) (S : Finset ℕ) := support x = S ∧ x.1 = S.card
def front (x : Stack) (n : ℕ) : Stack := (n,x.2)
theorem Lists.inj (d : Lists x S) : Set.InjOn x.2 (range x.1) :=
  card_image_iff.mp (by rw [card_range,← support,d.1,d.2])

theorem Lists.get (d : Lists x S) (h : i < x.1) : x.2 i ∈ S :=
  d.1 ▸ (mem_image_of_mem x.2 (mem_range.mpr h))

theorem Lists.exists (d : Lists x S) (h : i ∈ S) : ∃ j < x.1, x.2 j = i := by
  rw [← d.1] at h
  simpa [support] using h

theorem Lists.prefix (d : Lists x S) (b : n ≤ x.1) :
    Lists (x.front n) (support (x.front n)) :=
  ⟨rfl,show n = ((range n).image x.2).card from
    (card_range n).symm.trans (card_image_iff.mpr
      (d.inj.mono (by simpa using (range_mono b)))).symm⟩

theorem Lists.fresh (d : Lists x S) (b : n < x.1) : x.2 n ∉ support (x.front n) := by
  intro u
  obtain ⟨k,c,p⟩ := mem_image.mp u
  have h : k < n := mem_range.mp c
  exact h.ne (d.inj (mem_range.mpr (h.trans b)) (mem_range.mpr b) p)

theorem front_succ (x : Stack) (n : ℕ) :
    support (x.front (n+1)) = insert (x.2 n) (support (x.front n)) := by
  simp [front,support,range_add_one]

end Stack

abbrev Book := Stack × Mem ℕ
namespace Book
variable {z : Book}

def zero : Book := (Stack.zero,fun _ => 0)
def push (z : Book) (i : ℕ) : Book := (Stack.push z.1 i,store z.2 i z.1.1)
def erase (z : Book) (i : ℕ) : Book :=
  ((z.1.1-1,store z.1.2 (z.2 i) z.1.top),store z.2 z.1.top (z.2 i))

def Good (z : Book) (S : Finset ℕ) :=
  support z.1 = S ∧ ∀ j < z.1.1, z.2 (z.1.2 j) = j

theorem empty : Good zero ∅ := by simp [zero,Good,support,Stack.zero]

theorem Good.lists (p : Good z S) : Stack.Lists z.1 S := by
  refine ⟨p.1,?_⟩
  have h : Set.InjOn z.1.2 (range z.1.1) :=
    fun i m j n e => (p.2 _ (mem_range.mp m)).symm.trans
      ((congrArg z.2 e).trans (p.2 _ (mem_range.mp n)))
  rw [← p.1,support,card_image_iff.mpr h,card_range]

theorem Good.rank (p : Good z S) (h : i ∈ S) : z.2 i < z.1.1 ∧ z.1.2 (z.2 i) = i := by
  obtain ⟨j,y,rfl⟩ := p.lists.exists h
  rw [p.2 _ y]
  exact ⟨y,rfl⟩

theorem Good.push (p : Good z S) (h : i ∉ S) : Good (push z i) (insert i S) := by
  constructor
  · have n : Stack.Names id z.1 S := by simpa [Stack.Names,support] using p.1
    simpa [Stack.Names,support,Book.push] using n.push i
  intro j e
  change j < z.1.1+1 at e
  by_cases y : j = z.1.1
  · simp [Book.push,Stack.push,y]
  have u : j < z.1.1 := by omega
  have m : z.1.2 j ≠ i := fun d => h (d ▸ p.lists.get u)
  simp only [Book.push,Stack.push,store_other _ _ y,store_other _ _ m,p.2 _ u]

theorem Good.drop (p : Good z S) (h : i ∈ S) : Good (erase z i) (S.erase i) := by
  obtain ⟨u,e⟩ := p.rank h
  have a := p.2 (z.1.1-1) (by omega)
  have l (j) (t : j < z.1.1-1) :
      (erase z i).2 ((erase z i).1.2 j) = j := by
    by_cases b : j = z.2 i
    · simp [erase,b]
    have m : z.1.2 j ≠ z.1.top := by
      intro d
      exact t.ne ((p.2 j (by omega)).symm.trans ((congrArg z.2 d).trans a))
    simp only [erase,store_other _ _ b,store_other _ _ m,p.2 j (by omega)]
  refine ⟨?_,l⟩
  have c := (Good.lists (z:=erase z i) ⟨rfl,l⟩).2
  apply eq_of_subset_of_card_le
  · intro j t
    obtain ⟨k,d,rfl⟩ := mem_image.mp t
    have m : k < z.1.1-1 := mem_range.mp d
    by_cases f : k = z.2 i
    · simp only [erase,Stack.top,f,store_same]
      refine mem_erase.mpr ⟨fun a₁ => ?_,p.lists.get (by omega)⟩
      have b := (congrArg z.2 a₁).symm.trans a
      omega
    simp only [erase,store_other _ _ f]
    exact mem_erase.mpr ⟨fun a₁ => f ((p.2 _ (by omega)).symm.trans (congrArg z.2 a₁)),
      p.lists.get (by omega)⟩
  rw [← c,card_erase_of_mem h,← p.lists.2]
  exact le_rfl

end Book
end NR15.Root.DNS
