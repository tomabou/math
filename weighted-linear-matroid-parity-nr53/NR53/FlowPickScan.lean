import NR53.EditCountLists
import NR53.SparseKeysProgram

/-! Scan a stream of proposed addresses and append precisely those selected by a scalar test. Values beyond the live end are zero. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Uncut.Timeline.Track.Select
open Finset SparseKeys
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y : Type}
  {a : I → X} {T : I → ℝ} {n k j m : ℕ} {S : Finset ℕ} {e : Series}
  {b : ℕ → Bool} {f : ℕ → ℕ} {N M : X → ℕ} {g : X × ℕ → Bool} {u : X × ℕ → ℕ}
  {W : I → Finset ℕ} {E : I → Series}

def push (e : Series) (i : ℕ) : Series := (e.1+1,store e.2 e.1 i)

def fill (f : ℕ → ℕ) (b : ℕ → Bool) :=
  scan ((0,fun _ => 0) : Series) (fun i e => if b i then push e (f i) else e)

theorem fill_step (n : ℕ) :
    fill f b (n+1) = if b n then push (fill f b n) (f n) else fill f b n := rfl

theorem length_le (f : ℕ → ℕ) (b : ℕ → Bool) (n : ℕ) : (fill f b n).1 ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [fill_step]
    split
    · exact Nat.succ_le_succ ih
    exact Nat.le_succ_of_le ih

theorem found (f : ℕ → ℕ) (b : ℕ → Bool) (n : ℕ) :
    members (fill f b n) = ((range n).filter fun i => b i).image f := by
  induction n with
  | zero => simp [fill,scan,members]
  | succ n ih =>
    rw [fill_step,range_add_one,filter_insert]
    split
    · rw [image_insert,push,SparseKeys.append,ih]
    exact ih

theorem pay_fill (p : Fixed F N) (q : Fixed F u) (v : Fixed F g)
    (h : Budget T) (l : ∀ i, (N (a i):ℝ) ≤ T i) :
    Paid F a (fun i => fill (fun j => u (a i,j)) (fun j => g (a i,j)) (N (a i))) T := by
  have x := Fixed.var (F:=F) (X:=(X × ℕ) × Series)
  have w := x.snd.fst
  have d := (w.inc (.num 1)).pair (x.snd.snd.put w (x.fst.seq q))
  exact p.payScan ((Fixed.num 0).pair (Fixed.num 0).empty)
    ((x.fst.seq v).branch d x.snd) _ h l

/-! In the dense case the inputs are already in increasing order. Prove exact agreement with the mathematical enumeration without sorting. -/
structure Ascending (e : Series) : Prop where
  rise : ∀ i j, i < j → j < e.1 → e.2 i < e.2 j
  zero : ∀ i, e.1 ≤ i → e.2 i = 0

theorem Ascending.add (h : Ascending e) (u : ∀ i ∈ members e, i < n) :
    Ascending (push e n) := by
  constructor
  · intro i j a r
    change j < e.1+1 at r
    change store _ _ _ i < store _ _ _ j
    rw [store_other _ _ (show i ≠ e.1 by omega)]
    by_cases t : j = e.1
    · rw [t,store_same]
      exact u _ (mem_image_of_mem _ (mem_range.mpr (by omega)))
    rw [store_other _ _ t]
    exact h.rise i j a (by omega)
  intro i r
  change e.1+1 ≤ i at r
  exact (store_other e.2 n (show i ≠ e.1 by omega)).trans (h.zero i (by omega))

theorem increasing (b : ℕ → Bool) (n : ℕ) : Ascending (fill id b n) := by
  induction n with
  | zero => exact ⟨fun _ _ _ r => (Nat.not_lt_zero _ r).elim,fun _ _ => rfl⟩
  | succ n ih =>
    rw [fill_step]
    split
    · apply ih.add
      rw [found,image_id]
      exact fun _ h => mem_range.mp (mem_filter.mp h).1
    exact ih

theorem Ascending.exact (h : Ascending e) (p : members e = S) : e = addresses S := by
  have y : Set.InjOn e.2 (↑(range e.1) : Set ℕ) := by
    intro i u j v r
    rcases lt_trichotomy i j with a|a|a
    · exact ((h.rise _ _ a (mem_range.mp v)).ne r).elim
    · exact a
    exact ((h.rise _ _ a (mem_range.mp u)).ne r.symm).elim
  have q : e.1 = S.card := by rw [← p,members,card_image_iff.mpr y,card_range]
  have r : SparseKeys.Represents S e := ⟨q,p⟩
  let t := fun j : Fin S.card => e.2 j.val
  have m : StrictMono t := fun i j l => h.rise _ _ l (j.isLt.trans_eq q.symm)
  have w := orderEmbOfFin_unique (s:=S) rfl (fun j => r.one (j.isLt.trans_eq q.symm)) m
  refine Prod.ext q (funext fun i => ?_)
  change e.2 i = pointAt S 0 i
  by_cases l : i < S.card
  · rw [pointAt,dite_eq_left l];exact congrFun w ⟨i,l⟩
  rw [pointAt,dite_eq_right l]
  exact h.zero _ (by omega)

/-! Linear enumeration by a scalar predicate over an interval, including for zero length. -/
theorem dense (p : Fixed F N) (q : Fixed F g) (v : ∀ i j,
    j ∈ W i ↔ j < N (a i) ∧ g (a i,j) = true)
    (h : Budget T) (l : ∀ i, (N (a i):ℝ) ≤ T i) :
    Paid F a (fun i => addresses (W i)) T := by
  have w := pay_fill p (Fixed.right (X:=X) (Y:=ℕ)) q h l
  refine w.congr (fun i => (increasing (fun j => g (a i,j)) (N (a i))).exact ?_)
  rw [found,image_id]
  ext j
  rw [mem_filter,mem_range,v]

end NR53.Phys.Uncut.Timeline.Track.Select
