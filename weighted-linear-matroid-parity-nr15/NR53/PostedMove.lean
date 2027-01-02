import NR53.StartScan
import NR53.Unite

/-! Certified directions and a basis invariant in dual form.
A direction is issued only while its second axis is still unused.
The argument therefore does not require a determinant calculation
at every merge. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical

section
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {M : Table F H I} {i j : I}

structure Posted (F I : Type) where
  used : I → Prop
  v : I → I → F

namespace Posted
variable (L : Posted F I)
def Orth (z : I → F) := ∀ i, L.used i → z ⬝ᵥ L.v i = 0
def Complete := ∀ z, L.Orth z → (∀ i, ¬L.used i → z i = 0) → z = 0
def nil : Posted F I := ⟨fun _ => False,fun _ _ => 0⟩
def add (i : I) (x : I → F) : Posted F I :=
  ⟨fun j => j = i ∨ L.used j,Function.update L.v i x⟩

omit [Fintype I] [Field F] in
theorem fresh (i : I) (x : I → F) : (L.add i x).v i = x := Function.update_self ..

omit [Fintype I] [Field F] in
theorem same {x : I → F} (h : ¬L.used i) (a : L.used j) :
    (L.add i x).v j = L.v j :=
  Function.update_of_ne (show j ≠ i by rintro rfl; exact h a) ..

variable {L}
theorem Complete.next (h : L.Complete) (a : ¬L.used i) (x : I → F)
    (p : ∃ j, ∃ c : F, ¬L.used j ∧ i ≠ j ∧ x = axis F i - c • axis F j) :
    (L.add i x).Complete := by
  rintro z u v
  obtain ⟨j,c,m,n,rfl⟩ := p
  apply h
  · intro k b
    rw [← L.same (x := axis F i - c • axis F j) a b]
    exact u _ (Or.inr b)
  · intro k b
    by_cases e : k = i
    · subst k
      have t : z j = 0 := v _ (fun q => q.elim (Ne.symm n) m)
      have q := u i (Or.inl rfl)
      rw [fresh,dotProduct_sub,dotProduct_smul,dot_axis,dot_axis,
        t,smul_zero,sub_zero] at q
      exact q
    · exact v _ (fun q => q.elim e b)

end Posted

structure Ledger (E : R.Resolution) (M : Table F H I) (L : Posted F I) : Prop where
  board : Board E M
  permits : ∀ i, L.used i → R.permits M i
  inner : ∀ i, L.used i → ∀ j, L.v i j ≠ 0 → M (R.ofAxis j) = M (R.ofAxis i)
  gate : ∀ i, L.used i → (M (R.ofAxis i)).entry ⬝ᵥ L.v i = 0
  space : ∀ i, L.used i → L.v i ∈ R.W univ D.c
  basis : L.Complete
  narrow : ∀ i, L.used i → ¬(M (R.ofAxis i)).wide → L.v i = axis F i

namespace Ledger
variable {L : Posted F I} (a : Ledger E M L)
theorem initial (E : R.Resolution) : Ledger E R.blank Posted.nil :=
  ⟨empty_board E,fun _ h => False.elim h,fun _ h => False.elim h,
    fun _ h => False.elim h,fun _ h => False.elim h,
    fun _ _ h => funext fun j => h j id,fun _ h => False.elim h⟩

include a
theorem located (u : L.used i) : E.onPart (R.ofAxis i) (L.v i) := by
  intro j h
  by_contra m
  exact h (a.board.same (a.inner _ u _ m).symm)

theorem next (p : R.permits M i) (q : ¬L.used i) :
    Ledger E M (L.add i (R.ray M i)) := by
  refine ⟨a.board,fun j h => h.elim (by rintro rfl; exact p) (a.permits _),?_,?_,?_,
    a.basis.next q _ ?_,?_⟩
  · rintro j (rfl|h)
    · rw [Posted.fresh]
      exact a.board.supports _
    · rw [L.same q h]; exact a.inner _ h
  · rintro j (rfl|h)
    · rw [Posted.fresh]
      exact Cell.orth _ (a.board.nonzero _ p.1) _
    · rw [L.same q h]; exact a.gate _ h
  · rintro j (rfl|h)
    · rw [Posted.fresh]
      exact a.board.issue p
    · rw [L.same q h]; exact a.space _ h
  · have e := a.board.passive (R.ofAxis i)
    exact ⟨(M (R.ofAxis i)).pin,_,fun h => e (a.permits _ h),fun h => e (by rwa [← h]),rfl⟩

  · rintro j (rfl|h) n
    · have v := p.2
      rw [ite_eq_right n] at v
      have w := (congrArg (M (R.ofAxis j)).entry v).trans (a.board.narrow _ p.1 n)
      rw [Posted.fresh,ray,Cell.fix,w,zero_div,zero_smul,sub_zero]
    · rw [L.same q h]; exact a.narrow _ h n

end Ledger

end

/-! Transport the committed directions on changes of the partition.
The decisions refer to current contacts, times, and passive identifiers
only. The true decomposition is used in the proof alone. -/
section
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {M : Table F H I} {L : Posted F I} {i j : I} {k l : H}
namespace Ledger
variable (a : Ledger E M L)

include a

theorem ignition {r : I → F} {p : H → I} {n : ℕ} (h : ∀ k, (M k).time < n)
    (v : Signal E M r) (q : R.Picks r p) : Ledger E (R.fire M r p n) L := by
  refine ⟨a.board.activation h v q,?_,?_,?_,a.space,a.basis,?_⟩
  · intro i m
    have u := a.permits _ m
    simp only [Hubs.permits]
    rw [Board.stays u.1]
    exact u
  · intro i m j e
    have u := (a.permits _ m).1
    have f := a.inner _ m _ e
    rw [Board.stays (show (M (R.ofAxis j)).live by rw [f]; exact u),Board.stays u,f]
  · intro i m
    rw [Board.stays (a.permits _ m).1]
    exact a.gate _ m
  · intro i m
    rw [Board.stays (a.permits _ m).1]
    exact a.narrow _ m

theorem coalesce {d : I → Prop} (m : Compatible E M k d) : Ledger E (merge M k d) L :=
  ⟨m.valid_after,fun _ u => m.retains (a.permits _ u),
    fun _ u _ e => merge_congr (a.inner _ u _ e),
    fun _ u => m.preserves _ (a.inner _ u) (a.permits _ u).1 (a.gate _ u),
    a.space,a.basis,fun i h n => a.narrow i h (by
      unfold merge at n
      split at n
      · exact (n trivial).elim
      · exact n)⟩

end Ledger
end

end NR53.Skew.Hubs
