import NR15.Root.Join

/-! The physical disjoint set names are free to choose the heavier
component as parent. The semantic indices can be a sparse subset
of the memory addresses. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS
open NR53 NR15.Run NR15.Run.Forest Finset
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {i j : I} {S T C D M : Finset I} {e : I → ℕ}
  {t : Trial K L} {a : I → Finset I} {p q : Option I} {k l u : ℕ} {r : Mem ℕ}

def names (e : I → ℕ) := univ.image e
def root (e : I → ℕ) (r : Mem ℕ) (k : ℕ) := k ∈ names e ∧ r k = k
def fib (e : I → ℕ) (r : Mem ℕ) (k : ℕ) :=
  univ.filter fun i => r (e i) = k

@[simp] theorem mem_fib : i ∈ fib e r k ↔ r (e i) = k := by simp [fib]

theorem named (e : I → ℕ) (i : I) : e i ∈ names e := mem_image_of_mem _ (mem_univ _)

theorem root.live (v : root e r k) : (fib e r k).Nonempty := by
  obtain ⟨m,n⟩ := v
  obtain ⟨i,_,rfl⟩ := mem_image.mp m
  exact ⟨i,mem_fib.mpr n⟩

theorem fib_image (e : I → ℕ) (r : Mem ℕ) (k : ℕ) :
    (fib e r k).image e = block (names e) r k := by
  ext j
  simp [block,names]
  grind

theorem distinct (v : k ≠ l) : Disjoint (fib e r k) (fib e r l) :=
  disjoint_left.mpr fun _ m n => v ((mem_fib.mp m).symm.trans (mem_fib.mp n))

theorem fib_union (e : I → ℕ) (r : Mem ℕ) (k l : ℕ) :
    fib e (redirect r l k) k = fib e r k ∪ fib e r l := by
  ext i
  simp only [mem_fib,mem_union]
  unfold redirect
  split <;> grind

theorem apart (e : I → ℕ) (r : Mem ℕ) (v : u ≠ k) (h : u ≠ l) :
    fib e (redirect r l k) u = fib e r u := by
  ext i
  simp only [mem_fib]
  unfold redirect
  split <;> grind

theorem redirected (p : r k = k) (n : k ≠ l) :
    root e (redirect r l k) u ↔ root e r u ∧ u ≠ l := by
  unfold root redirect
  split <;> grind

abbrev Desk := Data × Mem Cell

namespace Desk
variable {x : Desk} {g : Report}

structure Valid (t : Trial K L) (a : I → Finset I) (e : I → ℕ)
    (x : Desk) (r : Mem ℕ) : Prop where
  injective : Function.Injective e
  forest : Forest.Good (names e) x.1 r
  data : ∀ k, root e r k → Cell.Good t a e (fib e r k) (x.2 k)

theorem Valid.find (v : Valid t a e x r) (i : I) : root e r (r (e i)) :=
  ⟨v.forest.root _ (named e i),v.forest.fixed _ (named e i)⟩

theorem Valid.size (v : Valid t a e x r) (u : root e r k) :
    Forest.size x.1 k = (fib e r k).card := by
  rw [v.forest.members _ u.1 u.2,← fib_image,card_image_of_injective _ v.injective]

theorem Valid.size_eq (v : Valid t a e x r) (u : root e r k) :
    Forest.size x.1 k = (names e).card ↔ fib e r k = univ := by
  rw [v.size u,names,card_image_of_injective _ v.injective]
  exact ⟨fun h => eq_of_subset_of_card_le (subset_univ _) h.ge,fun h => by rw [h]⟩

def edit (x : Desk) (k : ℕ) (y : Cell) : Desk := (x.1,store x.2 k y)

theorem Valid.edit (v : Valid t a e x r) {y : Cell}
    (h : Cell.Good t a e (fib e r k) y) : Valid t a e (Desk.edit x k y) r := by
  refine ⟨v.injective,v.forest,?_⟩
  intro u g
  by_cases b : u = k
  · subst u; simpa [Desk.edit]
  simpa [Desk.edit,store_other _ _ b] using v.data _ g

def weld (x : Desk) (k l : ℕ) (g : Report) : Desk :=
  (attach x.1 l k,store x.2 k (Cell.combine (x.2 k) (x.2 l) g))

theorem Valid.weld (v : Valid t a e x r) (m : root e r k) (n : root e r l)
    (d : k ≠ l) (u : Forest.size x.1 l ≤ Forest.size x.1 k)
    (h : Cell.Good t a e (fib e r k ∪ fib e r l) (Cell.combine (x.2 k) (x.2 l) g)) :
    Valid t a e (Desk.weld x k l g) (redirect r l k) := by
  refine ⟨v.injective,v.forest.attach_smaller n.1 m.1 n.2 m.2 d.symm u,?_⟩
  intro j s
  obtain ⟨b,f⟩ := (redirected m.2 d).mp s
  by_cases z : j = k
  · subst j; simpa [Desk.weld,fib_union] using h
  simpa [Desk.weld,store_other _ _ z,apart _ _ z f] using v.data j b

end Desk
end NR15.Root.DNS
