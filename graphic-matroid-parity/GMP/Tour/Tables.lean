import GMP.Shell.Groups
import GMP.Tour.Parity

/-!
# Rank translations between tour versions

Token names are permanent. The endpoints of a non-tree edge are
stationary visits, and the endpoints of a tree edge are its traversals.
A change in tree status swaps the successors of those visits. As a
result, every version is a permutation of exactly the same tokens.

A table is sorted by origin. Each tile stores origin, target and length.
Repeated boundary positions are permitted and add only empty tiles.
This makes composition an additive operation on table lengths.
-/

namespace GMP.Tour

abbrev Tile := ℕ × ℕ × ℕ
abbrev Table := Array Tile
abbrev Atlas := Table × Table

def tile (p : Table) (i : ℕ) : Tile := p[i]?.getD (0,0,0)

def start (p : Table) (i : ℕ) := (tile p i).1
def target (p : Table) (i : ℕ) := (tile p i).2.1
def len (p : Table) (i : ℕ) := (tile p i).2.2

def limit (L : ℕ) (p : Table) (i : ℕ) :=
  if i+1 < p.size then start p (i+1) else L

def Mark (p : Table) (x : ℕ) := ∃ i < p.size, start p i = x

structure Perm (L : ℕ) (f g : ℕ → ℕ) : Prop where
  forward : ∀ x < L, f x < L
  backward : ∀ y < L, g y < L
  left : ∀ x < L, g (f x) = x
  right : ∀ y < L, f (g y) = y

def Smooth (L : ℕ) (f : ℕ → ℕ) (boundary : ℕ → Prop) :=
  ∀ x, x+1 < L → ¬ boundary (x+1) → f (x+1) = f x+1

structure Translates (L : ℕ) (f : ℕ → ℕ) (p : Table) : Prop where
  nonempty : 0 < p.size
  origin : start p 0 = 0
  bound : ∀ i < p.size, start p i < L
  sorted : ∀ i j, i ≤ j → j < p.size → start p i ≤ start p j
  output : ∀ i < p.size, target p i = f (start p i)
  lengths : ∀ i < p.size, len p i = limit L p i - start p i
  smooth : Smooth L f (Mark p)

structure Movement (L : ℕ) (f g : ℕ → ℕ) (a : Atlas) : Prop where
  perm : Perm L f g
  forward : Translates L f a.1
  backward : Translates L g a.2
  size : a.1.size = a.2.size
  paired : ∀ x < L, Mark a.1 x ↔ Mark a.2 (f x)

variable {L x y i j : ℕ} {f g u v : ℕ → ℕ} {a b : Atlas} {p : Table}

namespace Perm

theorem symm (h : Perm L f g) : Perm L g f :=
  ⟨h.backward,h.forward,h.right,h.left⟩

theorem then_do (h : Perm L f g) (k : Perm L u v) :
    Perm L (u ∘ f) (g ∘ v) :=
  ⟨fun x hx => k.forward _ (h.forward x hx),fun y hy => h.backward _ (k.backward y hy),
   fun x hx => by simp [k.left _ (h.forward x hx),h.left _ hx],
   fun y hy => by simp [h.right _ (k.backward y hy),k.right _ hy]⟩

theorem inverse (h : Perm L f g) (hx : x < L) (hy : y < L) :
    f x = y ↔ g y = x := by
  constructor
  · rintro rfl
    exact h.left _ hx
  · rintro eq
    rw [← eq,h.right _ hy]

theorem stationary (L : ℕ) : Perm L id id := ⟨fun _ h => h,fun _ h => h,by simp,by simp⟩

end Perm

theorem Smooth.on_interval {boundary : ℕ → Prop} (h : Smooth L f boundary) (le : x ≤ y)
    (hy : y < L) (none : ∀ z, x < z → z ≤ y → ¬ boundary z) :
    f y = f x+(y-x) := by
  induction y, le using Nat.le_induction with
  | base => simp
  | succ y le ih =>
    rw [h _ hy (none _ (by omega) le_rfl),ih (by omega) (fun z hz lim => none z hz (by omega))]
    omega

theorem Smooth.backward {P Q : ℕ → Prop} (h : Smooth L f P) (perm : Perm L f g)
    (zero : P 0) (pair : ∀ x < L, P x → Q (f x)) : Smooth L g Q := by
  intro y hy miss
  have hg := perm.backward _ hy
  have eq := perm.right _ hy
  cases hx : g (y+1) with
  | zero =>
    rw [hx] at hg eq
    exact (miss (eq ▸ pair _ hg zero)).elim
  | succ x =>
    rw [hx] at hg eq
    have ne : ¬ P (x+1) := fun p => miss (eq ▸ pair _ hg p)
    rw [h _ hg ne,Nat.succ_inj] at eq
    rw [(perm.inverse (by omega) (by omega)).mp eq]

theorem Smooth.hits_zero {P : ℕ → Prop} (h : Smooth L f P) (perm : Perm L f g)
    (pos : 0 < L) (zero : P 0) : P (g 0) := by
  have hg := perm.backward _ pos
  have eq := perm.right _ pos
  cases hx : g 0 with
  | zero => exact zero
  | succ x =>
    rw [hx] at hg eq
    by_contra miss
    have := h _ hg miss
    omega

namespace Translates

theorem pos (h : Translates L f p) : 0 < L := by
  have bound := h.bound _ h.nonempty
  rwa [h.origin] at bound

theorem zero (h : Translates L f p) : Mark p 0 := ⟨0,h.nonempty,h.origin⟩

theorem mark_bound (h : Translates L f p) (mk : Mark p x) : x < L := by
  obtain ⟨i,hi,rfl⟩ := mk
  exact h.bound i hi

theorem lim (h : Translates L f p) (hi : i < p.size) :
    start p i ≤ limit L p i ∧ limit L p i ≤ L := by
  unfold limit
  split
  · next ok => exact ⟨h.sorted _ _ (by omega) ok,(h.bound _ ok).le⟩
  exact ⟨(h.bound _ hi).le,le_rfl⟩

theorem interior (h : Translates L f p) (hi : i < p.size)
    (left : start p i < x) (right : x < limit L p i) : ¬ Mark p x := by
  rintro ⟨j,hj,rfl⟩
  by_cases le : j ≤ i
  · exact left.not_ge (h.sorted j i le hi)
  have bound : i+1 < p.size := by omega
  rw [limit,ite_eq_left bound] at right
  exact right.not_ge (h.sorted (i+1) j (by omega) hj)

theorem translate (h : Translates L f p) (hi : i < p.size)
    (left : start p i ≤ x) (right : x < limit L p i) :
    f x = target p i+(x-start p i) := by
  rw [h.output _ hi]
  exact h.smooth.on_interval left (right.trans_le (h.lim hi).2)
    (fun _ lt le => h.interior hi lt (by omega))

end Translates

namespace Movement

theorem symm (h : Movement L f g a) : Movement L g f a.swap := by
  refine ⟨h.perm.symm,h.backward,h.forward,h.size.symm,?_⟩
  intro y hy
  have eq := h.paired _ (h.perm.backward _ hy)
  rw [h.perm.right _ hy] at eq
  exact eq.symm

theorem composed (h : Movement L f g a) (k : Movement L u v b) :
    Smooth L (u ∘ f) (fun x => Mark a.1 x ∨ Mark b.1 (f x)) := by
  intro x hx miss
  obtain ⟨first,second⟩ := not_or.mp miss
  have eq := h.forward.smooth _ hx first
  have lt := h.perm.forward _ hx
  rw [eq] at second lt
  simpa [eq] using k.forward.smooth _ lt second

end Movement

end GMP.Tour
