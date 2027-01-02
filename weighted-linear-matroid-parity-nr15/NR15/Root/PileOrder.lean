import NR15.Root.Pile

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Pile
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Display
variable {F : Type} [Field F] [DecidableEq F] {X : Type}
  {i j k a b t l m n : ℕ} {Y Z : Cards F} {B C : Gate.Board}
  {T U V W : Finset ℕ} {g : ℕ → ℕ} {s q : Stack}

variable {d : Deck}

variable (w : Sorted s T)
include w
theorem Sorted.first (u : 0 < s.1) : s.2 0 ∈ T ∧ ∀ j ∈ T, s.2 0 ≤ j := by
  refine ⟨w.list.get u,?_⟩
  intro j d
  obtain ⟨i,p,rfl⟩ := w.list.exists d
  rcases (Nat.zero_le i).eq_or_lt with h|h
  · rw [h]
  exact (w.order _ _ h p).le

theorem Sorted.last (u : 0 < s.1) : s.top ∈ T ∧ ∀ j ∈ T, j ≤ s.top := by
  have h : s.1-1 < s.1 := by omega
  refine ⟨w.list.get h,?_⟩
  intro j d
  obtain ⟨i,p,rfl⟩ := w.list.exists d
  rcases (show i ≤ s.1-1 by omega).eq_or_lt with q|q
  · rw [q];exact le_rfl
  exact (w.order _ _ q h).le

theorem Sorted.drop (u : 0 < s.1) : Sorted (Stack.pop s) (T.erase s.top) := by
  have h : s.1-1 < s.1 := by omega
  have b := w.list.prefix h.le
  have g : support (Stack.front s (s.1-1)) = T.erase s.top := by
    ext i
    rw [mem_erase]
    constructor
    · rintro p
      obtain ⟨j,r,rfl⟩ := b.exists p
      change j < s.1-1 at r
      exact ⟨(w.order _ _ r h).ne,w.list.get (r.trans h)⟩
    rintro ⟨p,a⟩
    obtain ⟨j,r,rfl⟩ := w.list.exists a
    exact b.get (show j < s.1-1 from lt_of_le_of_ne (by omega) (fun z => p (by rw [z]; rfl)))
  rw [g] at b
  exact ⟨b,fun i j p y => w.order i j p (lt_trans y h)⟩

omit w in
theorem members_insert (k : ℕ) :
    group g (insert i T) k =
    if g i = k then insert i (group g T k) else group g T k := by
  rw [group,group,filter_insert]

omit w in
theorem group_empty : group g T k = ∅ ↔ k ∉ T.image g := by
  rw [eq_empty_iff_forall_notMem]
  simp [mem_image,in_group]

end NR15.Root.Pile
