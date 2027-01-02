import NR15.Root.PipeOrder

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Pipe
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F : Type} [Field F] {P Q R V H G S T D E : Finset ℕ}
  {i j k l m n : ℕ} {r : ℕ → ℕ}
  {A B C Y : Columns F} {a b c d u v x y : Col F}
variable (w : Tried R V r A B a b c d)
include w

omit w in
theorem Flow.equal (v : Flow R r a c) (p : i ∈ R) (q : j ∈ R)
    (e : r i = r j) : a i = a j := (v.copy _ p).symm.trans (e ▸ v.copy _ q)

theorem Tried.injective (p : P ⊆ R) (q : Pair V A a b P) : Set.InjOn r P := by
  intro i m j n e
  exact Relay.distinct_row q m n
    (fun k z => (w.flow k (mem_inter.mp z).2).equal (p m) (p n) e)
    (w.left.equal (p m) (p n) e) (w.right.equal (p m) (p n) e)

theorem Tried.up (p : P ⊆ R) (q : Pair V A a b P) :
    Pair (plus r V) B c d (plus r P) := by
  have h := w.injective p q
  refine ⟨by rw [w.back p,q.two],?_⟩
  intro y z l g
  have f : Vanish P (y ∘ r) := by
    apply q.inject
    · intro j m
      obtain ⟨v,a₀⟩ := mem_inter.mp m
      rw [← w.pick p h (w.flow _ a₀)]
      exact z _ (mem_inter.mpr ⟨more v,more a₀⟩)
    · rwa [← w.pick p h w.left]
    rwa [← w.pick p h w.right]
  intro i m
  rcases mem_plus.mp m with t|⟨k,t,rfl⟩
  · by_cases e : r i = i
    · exact (congrArg y e).symm.trans (f i t)
    have s := w.transit _ (p t) e
    exact (w.unit p h (w.wire _ s e) y t).symm.trans
      (z _ (mem_inter.mpr ⟨lift t,lift s⟩))
  exact f _ t

omit w in
def moved (P : Finset ℕ) (r : ℕ → ℕ) (x : Col F) (j : ℕ) :=
  if h : ∃ i ∈ P, r i = j then x h.choose else 0

omit w in
theorem moved_at (h : Set.InjOn r P) (x : Col F) (m : i ∈ P) :
    moved P r x (r i) = x i := by
  have u : ∃ j ∈ P, r j = r i := ⟨_,m,rfl⟩
  rw [moved,dite_eq_left u,h u.choose_spec.1 m u.choose_spec.2]

omit w in
theorem Places.moved_off (w : Places R V r) (p : P ⊆ R) (m : i ∈ R)
    (e : r i ≠ i) : moved P r x i = 0 := by
  rw [moved,dite_eq_right]
  rintro ⟨j,t,a⟩
  by_cases h : r j = j
  · exact e ((congrArg r (a.symm.trans h)).trans a)
  exact w.free _ (p t) h (a.symm ▸ m)

omit w in
theorem Places.pick_moved (w : Places R V r) (p : P ⊆ R) (h : Set.InjOn r P)
    (a : Flow R r c d) (x : Col F) :
    DP.read (plus r P) (moved P r x) d = DP.read P x c := by
  rw [w.pick p h a]
  exact read_congr (fun _ m => moved_at h x m) (fun _ _ => rfl)

end NR15.Root.Pipe
