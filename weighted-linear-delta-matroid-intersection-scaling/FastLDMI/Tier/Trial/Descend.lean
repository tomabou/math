import FastLDMI.Tier.Trial.Start

/-! # Which later operations belong to this test -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Trial
open Polar Arbor Traverse Pulse Stream MM MM.Schur Polar.Frontier
noncomputable section
open Material
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k j : ℕ} {e : V ≃ Fin m} {s : Traverse.Entry V K}
  {F : Jobs V K k} {r : Axis V}
  {C D : Fin m → Prop} {E T : Finset (Fin n)} {w u a : Fin n} {i : Fin m}
  {R S : Grid (Fin m) (Fin n) K} {G G' : Sq K (m+n)}
  {L B : Sq K m} {v : Batch.Frame V K} {P : Packet (Fin m) K}

variable {L₀ : Finset V} {A : Polar.Change (Fin m) K}
  {E₀ : Finset (Fin (k+k))} {G₀ G₁ : Square K m k}
  {i₀ j₀ : Fin k}


def domain (e : V ≃ Fin m) (L₀ : Finset V) : Fin m → Prop := fun i => e.symm i ∈ L₀

def Respect (L₀ : Finset V) (s : Traverse.Entry V K) :=
  ∀ i ∈ s.item.scope, i ∈ L₀ ↔ s.item.hub ∈ L₀

def selected (F : Jobs V K k) (L₀ : Finset V) (i : Fin k) :=
  if (F i).item.hub ∈ L₀ then activeAt F i else ∅

def touched (F : Jobs V K k) (L₀ : Finset V) (j : ℕ) :=
  (Stream.setOf k j).biUnion (selected F L₀)

def subchain (e : V ≃ Fin m) (F : Jobs V K k) (L₀ : Finset V) :
    (j : ℕ) → j ≤ k → Polar.Change (Fin m) K
  | 0,_ => 1
  | j+1,h =>
    let i := (⟨j,h⟩ : Fin k)
    let y := subchain e F L₀ j (Nat.le_of_succ_le h)
    if (F i).item.hub ∈ L₀ then motion e (F i) * y else y

section
omit [Fintype V]

theorem Respect.chosen (e : V ≃ Fin m) (a : Good s) (g : Respect L₀ s)
    (u : s.item.hub ∈ L₀) : Local (domain e L₀) s e :=
  (localize e a).widen fun _ t => (g _ t).mpr u

omit [Field K] [DecidableEq V] in
theorem Respect.omitted (e : V ≃ Fin m) (g : Respect L₀ s)
    (u : s.item.hub ∉ L₀) : Separate (domain e L₀) (Trial.region e s) :=
  fun _ v t => u ((g _ t).mp v)

omit [Field K] in
theorem touched_zero (F : Jobs V K k) (L₀ : Finset V) : touched F L₀ 0 = ∅ := by
  simp [touched,set_zero]

omit [Field K] in
theorem touched_step (F : Jobs V K k) (L₀ : Finset V) (i : Fin k) :
    touched F L₀ (i.val+1) = selected F L₀ i ∪ touched F L₀ i.val := by
  rw [touched,set_step,biUnion_insert,touched]

omit [Field K] in
theorem touched_subset (F : Jobs V K k) (L₀ : Finset V) (j : ℕ) :
    touched F L₀ j ⊆ mandatory F j := by
  intro u p
  obtain ⟨i,h,t⟩ := mem_biUnion.mp p
  refine mem_biUnion.mpr ⟨i,h,?_⟩
  unfold selected at t
  split at t
  · exact t
  contradiction

omit [Field K] in
theorem touched_iff (F : Jobs V K k) (L₀ : Finset V) (j : ℕ) (a : Fin (k+k)) :
    a ∈ touched F L₀ j ↔
      ∃ i : Fin k, i.val < j ∧ (F i).item.hub ∈ L₀ ∧ a ∈ activeAt F i := by
  simp only [touched,Stream.setOf,mem_biUnion,mem_filter,mem_univ,true_and,selected]
  exact exists_congr fun i => by split <;> simp_all

end

theorem reserve_ignore (a : Good (F i₀)) (r : Axis V) (e : V ≃ Fin m)
    (d : Reserve G₀ ∅ (i₀.val+1)) : Reserve (applyList G₀ (slice r e F i₀)) ∅ i₀.val := by
  intro j h
  obtain ⟨_,_,u,v⟩ := reserve_step r e i₀ a d j h
  exact ⟨notMem_empty _,notMem_empty _,u,v⟩

theorem transfer (r : Axis V) (e : V ≃ Fin m) (F : Jobs V K k) (L₀ : Finset V)
    (a : ∀ i, Good (F i)) (j : ℕ) (h : j ≤ k)
    (w : ∀ i : Fin k, i.val < j → Respect L₀ (F i))
    (v : Alt G₀) (u : Reserve G₀ ∅ j) (b : Reserve G₁ E₀ j)
    (y : Shadow (domain e L₀) E₀ G₀ G₁ A) :
    ∃ X, Shadow (domain e L₀) (touched F L₀ j ∪ E₀)
      (applyList G₀ (body r e F j h)) X (A * subchain e F L₀ j h) := by
  induction j generalizing A G₀ G₁ E₀ with
  | zero =>
    rw [body,touched_zero,empty_union,subchain,Matrix.mul_one]
    exact ⟨_,y⟩
  | succ j ih =>
    let i : Fin k := ⟨j,h⟩
    have vv := result_alt v (slice r e F i)
    have uu := reserve_ignore (a i) r e u
    have ww : ∀ v : Fin k, v.val < j → Respect L₀ (F v) :=
      fun _ p => w _ (Nat.lt_succ_of_lt p)
    obtain ⟨_,_,c,d⟩ := u i (Nat.lt_succ_self _)
    obtain ⟨m,n,x,t⟩ := b i (Nat.lt_succ_self _)
    have z := w i (Nat.lt_succ_self _)
    rw [body,Pending.apply_append,touched_step F L₀ i,subchain]
    change ∃ X, Shadow _ (selected F L₀ i ∪ touched F L₀ i.val ∪ E₀)
      (applyList (applyList G₀ (slice r e F i)) (body r e F j _)) X
      (A * (if (F i).item.hub ∈ L₀ then _ else _))
    unfold selected
    by_cases g : (F i).item.hub ∈ L₀
    · have k' : right i ∉ insert (left i) E₀ := by simp [n,Ne.symm (split_slots i i)]
      have p := y.step (a i) (z.chosen e (a i) g) r v c d x t m k'
      rw [activate_eq F i] at p
      rw [if_pos g,if_pos g,← Matrix.mul_assoc,union_comm (activeAt F i),union_assoc]
      exact ih (Nat.le_of_succ_le h) ww vv uu (reserve_step r e i (a i) b) p
    have p := y.skip (a i) (localize e (a i)) (z.omitted e g) r m n
    rw [if_neg g,if_neg g,empty_union]
    exact ih (Nat.le_of_succ_le h) ww vv uu
      (fun i t => b i (Nat.lt_succ_of_lt t)) p

end
end FastLDMI.Tier.Trial
