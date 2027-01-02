import NR15.Cedar.Path

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cedar

open NR53 NR53.Front NR53.Phys NR53.Phys.Roll NR53.Phys.Reader NR53.Phys.Reader.Collect
open NR53.Branched NR53.Branched.Refill NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m k l t r s b : ℕ}
  {z : Layer F} {f g y : Replace.Packet F}
  {i j : Fin n} {x : Refill.File F} {a : Fin n → Fin n} {p : Fin n → ℤ}
  {S : Set (Fin n)} {h : Fin n → Pile F} {d : Plate F n}
  {u v : Pile F}
variable {a₀ a₁ : Entry F} {q q' : List (Entry F)}


structure Marked (n : ℕ) (f : Replace.Packet F) (t : ℕ) : Prop where
  sorted : Seq (Old.area n f) 0 t
  named : ∀ k < t, ∃ i ∈ Old.area n f k, (f.2.1.2 k).1 = i.val

structure Top (n : ℕ) (f : Replace.Packet F) (t k : ℕ) : Prop where
  bound : k < t
  end_at : ∀ l, k < l → l < t → Disjoint (Old.area n f k) (Old.area n f l)

theorem Marked.first (u : Marked n f (k+1)) : Marked n f k :=
  ⟨fun i j a b c => u.sorted _ _ a b (Nat.lt_succ_of_lt c),
    fun i c => u.named i (Nat.lt_succ_of_lt c)⟩

theorem terminal (n : ℕ) (f : Replace.Packet F) (k : ℕ) : Top n f (k+1) k :=
  ⟨Nat.lt_succ_self _,fun _ h w => by omega⟩

theorem at_head (m : i ∈ Old.area n f k) :
    code f i.val (k+1) = item f k i.val :: code f i.val k :=
  ite_eq_left m

theorem skipped (m : i ∉ Old.area n f k) : code f i.val (k+1) = code f i.val k :=
  ite_eq_right m

theorem Top.read (v : Top n f t k) (h : i ∈ Old.area n f k) :
    code f i.val t = item f k i.val :: code f i.val k := by
  induction t with
  | zero => have := v.bound; omega
  | succ t ih =>
    have b := v.bound
    rcases (Nat.le_of_lt_succ b).eq_or_lt with rfl|b₀
    · exact at_head h
    rw [skipped (i:=i) (f:=f) (k:=t)
      (fun d => Set.disjoint_left.mp (v.end_at _ b₀ (Nat.lt_succ_self _)) h d)]
    exact ih ⟨b₀,fun _ l t => v.end_at _ l (Nat.lt_succ_of_lt t)⟩

theorem Marked.locate (u : Marked n f t) (a : code f i.val t = a₀::q) :
    ∃ k, Top n f t k ∧ i ∈ Old.area n f k ∧ (f.2.1.2 k).1 = a₀.1 := by
  induction t with
  | zero => cases a
  | succ t ih =>
    by_cases b : i ∈ Old.area n f t
    · rw [at_head b] at a
      exact ⟨t,terminal ..,b,congrArg Prod.fst (List.cons.inj a).1⟩
    rw [skipped b] at a
    obtain ⟨k,w,d,h⟩ := ih u.first a
    refine ⟨_,⟨Nat.lt_succ_of_lt w.bound,?_⟩,d,h⟩
    intro l m e
    rcases (Nat.le_of_lt_succ e).eq_or_lt with rfl|e
    · exact Set.disjoint_left.mpr (fun _ hi hj =>
        b (u.sorted.nested (Nat.zero_le _) m.le (Nat.lt_succ_self _) hi hj d))
    exact w.end_at _ m e


end NR15.Cedar
