import NR53.FlowPickScan

/-! Charge deduplication, digit sorting and the zero padding needed for exact equality with the specified address array. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Uncut.Timeline.Track.Select
open Finset SparseKeys
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y : Type}
  {a : I → X} {T : I → ℝ} {n k j m : ℕ} {S : Finset ℕ} {e : Series}
  {b : ℕ → Bool} {f : ℕ → ℕ} {N M : X → ℕ} {g : X × ℕ → Bool} {u : X × ℕ → ℕ}
  {W : I → Finset ℕ} {E : I → Series}

def tidy (e : Series) : Series := (e.1,tab 0 e.1 e.2)

theorem sorted (x : SparseKeys.Packet) (u : Bounded x.1 x.2) :
    tidy (normalize x) = addresses (members x.2) := by
  obtain ⟨r,h⟩ := normalize_spec x u
  refine Prod.ext r (funext fun j => ?_)
  dsimp only [tidy,addresses]
  rw [r]
  by_cases t : j < (members x.2).card
  · rw [tab_in _ _ t];exact h _ t _
  rw [tab_out _ _ (le_of_not_gt t),pointAt,dite_eq_right t]

theorem pay_tidy (h : Budget T) (l : ∀ i, ((E i).1:ℝ) ≤ T i) :
    Paid F E (fun i => tidy (E i)) T := by
  have x := Fixed.var (F:=F) (X:=Series)
  have y := Fixed.var (F:=F) (X:=Series × ℕ)
  exact (x.fst.paid E h).pair (x.fst.payTab (.num 0) (y.fst.snd.get y.snd) _ h l)

theorem pay_members (x : I → SparseKeys.Packet) (h : Budget T)
    (l : ∀ i, (sortCost (x i).1 (x i).2.1:ℝ) ≤ T i)
    (u : ∀ i, Bounded (x i).1 (x i).2) :
    Paid F x (fun i => addresses (members (x i).2)) T := by
  have b (i) : ((normalize (x i)).1:ℝ) ≤ T i := by
    rw [(normalize_spec _ (u i)).1]
    exact (Nat.cast_le.mpr (show (members (x i).2).card ≤ (x i).2.1+2 from
      card_image_le.trans ((card_range _).le.trans (Nat.le_add_right ..)))).trans
        ((Nat.cast_le.mpr (cost_min _ _)).trans (l i))
  exact ((paid_normalize x l).seq (pay_tidy h b)).congr (fun i => sorted _ (u i))

/-! Accept unordered, repeated and out-of-range proposals. Only accepted addresses need be in range. -/
theorem sparse (p : Fixed F N) (r : Fixed F M) (q : Fixed F u) (v : Fixed F g)
    (h : Budget T) (l : ∀ i, (sortCost (M (a i)) (N (a i)):ℝ) ≤ T i)
    (w : ∀ i j, j ∈ W i → j < M (a i))
    (t : ∀ i j, j ∈ W i ↔ ∃ k < N (a i), g (a i,k) = true ∧ u (a i,k) = j) :
    Paid F a (fun i => addresses (W i)) T := by
  let x := fun i => fill (fun j => u (a i,j)) (fun j => g (a i,j)) (N (a i))
  have m (i) : members (x i) = W i := by
    ext j
    simp only [x,found,mem_image,mem_filter,mem_range,t]
    exact ⟨fun ⟨k,⟨e,c⟩,d⟩ => ⟨k,e,c,d⟩,fun ⟨k,e,c,d⟩ => ⟨k,⟨e,c⟩,d⟩⟩
  have d (i) : Bounded (M (a i)) (x i) := by
    intro j e
    apply w
    rw [← m]
    exact mem_image_of_mem _ (mem_range.mpr e)
  have b : Paid F a x T := pay_fill p q v h fun i =>
    (Nat.cast_le.mpr ((Nat.le_add_right _ 2).trans (cost_min ..))).trans (l i)
  have z := (r.paid a h).pair b
  exact (z.seq (pay_members _ h (fun i => (Nat.cast_le.mpr
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (length_le ..) _))).trans (l i)) d)).congr
    (fun i => congrArg addresses (m i))

end NR53.Phys.Uncut.Timeline.Track.Select
