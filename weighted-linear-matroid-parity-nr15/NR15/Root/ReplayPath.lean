import NR15.Root.Registry

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


namespace Symbol
open NR15.DP Finset
variable {V R X Y P Q U₀ N : Finset ℕ}
    {A B : Columns F} {a b c d : Col F} {i j k n : ℕ} {r : F}

variable {u v w : ℕ → ℕ}

theorem reattach {C : Cut V R A} (g : DP.Open R V A)
    (q : Best R (Pair V A C.out b) P) (z : Vanish C.part C.out)
    (p : C.Tag c) (m : Present R c) (d : Chain C.part A c Q)
    (t : ∀ j ∈ R, j ∉ C.part → a j = b j) :
    Best R (Pair V A c a) (P ∪ Q) ∧ Disjoint P Q := by
  have l := q.ok.inside q.sub C.sub C.rank (Line.refl _ _ _)
  have x := l.below g.dag (inter_subset_left.trans q.sub) (inter_subset_right.trans C.sub)
    (i:=0) (fun _ h _ => z _ (mem_inter.mp h).2)
  have e : Disjoint P C.part := disjoint_left.mpr fun _ v w =>
    (Nat.not_lt_zero _) (x _ (mem_inter.mpr ⟨v,w⟩))
  have h := (C.output.mend g.dag g.live q p m t d)
  rw [sdiff_eq_self_of_disjoint e] at h
  exact ⟨h,e.mono_right (d.best g.dag C.rows C.sub g.live C.rank p.choose_spec m).sub⟩

/-- A chain can be read from one globally last row per normal column. -/
inductive Replay (X : Finset ℕ) (A : Columns F) (i : ℕ) :
    ℕ → Finset ℕ → Prop where
  | endAt {j : ℕ} (z : ∀ k ∈ X, i ≤ k → A j k = 0) : Replay X A i j ∅
  | more {j k : ℕ} {P : Finset ℕ} (t : Peak X (A j) k) (l : i ≤ k)
      (next : Replay X A i k P) : Replay X A i j (insert k P)

variable (r₀ : Registry R V X Y N A u)
include r₀

theorem Registry.replay (m : i ∈ N) (p : Replay X A (u i) i P) :
    Chain (cell X u i) A (A i) P := by
  suffices ∀ j Q, Replay X A (u i) j Q → j ∈ N → u j = u i →
      Chain (cell X u i) A (A j) Q from this _ _ p m rfl
  intro j Q y
  induction y with
  | @endAt j d =>
    intro _ _
    exact .done fun k v => d k (mem_cell.mp v).1 (r₀.representative m v)
  | @more j k P t l _ ih =>
    intro n o
    have e := r₀.latest n t.1 (o.symm ▸ l) t.2.1
    exact .step (mem_cell.mpr ⟨t.1,e.trans o⟩) t.2.1
      (fun _ q => t.2.2 _ (mem_cell.mp q).1) (ih (r₀.transit t.1) (e.trans o))

theorem Registry.add (m : i ∈ N) (p : Replay X A (u i) i Q)
    (h : Best R (Pair V A (A (u i)) b) P)
    (t : ∀ j ∈ R, j ∉ cell X u i → a j = b j) :
    Best R (Pair V A (A i) a) (P ∪ Q) ∧ Disjoint P Q := by
  obtain ⟨C,d,e,y⟩ := r₀.cut m
  have l : Vanish C.part C.out := by rw [d,e]; exact fun _ => r₀.line m
  rw [← e] at h
  rw [← d] at t
  have z := r₀.replay m p
  rw [← d] at z
  exact reattach r₀.board.open_ h l y (r₀.board.visible (r₀.visible _ m)) z t

end Symbol
end NR15.Root.Flag
