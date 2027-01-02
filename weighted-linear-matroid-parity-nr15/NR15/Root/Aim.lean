import NR15.Root.ExposeClass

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

/-- The last ordinary row decides all the one-source tests.
Dedicated rows are scanned separately, from the end down. -/
structure Aim (X : Finset ℕ) (c d : Col F) (k : ℕ) : Prop where
  top : Peak (normal X) c k
  zero : ∀ j ∈ normal X, k ≤ j → d j = 0

variable {t : F} (s : Scene R V X Y A) (p : Aim X c d k)

theorem Aim.direct (e : Ends (normal X) a b k)
    (m : k ∈ normal X) (n : a k ≠ 0) (z : b k = 0) :
    Aim X a b k :=
  ⟨⟨m,n,fun _ w y => (e _ w y).1⟩,fun _ w y =>
    y.eq_or_lt.elim (fun r => r ▸ z) (fun l => (e _ w l).2)⟩

theorem Aim.subtract (e : Ends (normal X) a b k)
    (m : k ∈ normal X) (n : b k ≠ 0) (z : a k = t * b k) :
    Aim X b (a - t • b) k := by
  apply Aim.direct _ m n (by rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,z,sub_self])
  intro j l r
  obtain ⟨u,v⟩ := e _ l r
  simp [u,v]

include p

theorem Aim.hit : Present (normal X) c := ⟨_,p.top.1,p.top.2.1⟩
theorem Aim.touched (t : Present (normal X) d) : k ∈ X := by
  rcases mem_insert.mp p.top.1 with rfl|n
  · obtain ⟨j,a,m⟩ := t
    exact (m (p.zero _ a (Nat.zero_le _))).elim
  exact n

theorem Aim.late (v : ∀ i ∈ Y, k < i → c i = 0 ∧ d i = 0) (q : 1 ≤ k)
    (e : R = shell (X ∪ Y)) : Ends R c d k := by
  intro i m t
  have w : i ≠ 1 := (q.trans_lt t).ne'
  have z : i ≠ 0 := (Nat.zero_lt_of_lt t).ne'
  rw [e] at m
  simp only [shell,normal,mem_insert,mem_union] at m
  rcases (m.resolve_left w).resolve_left z with a|a
  · have h : i ∈ normal X := mem_insert_of_mem a
    exact ⟨p.top.2.2 _ h t,p.zero _ h t.le⟩
  exact v _ a t

theorem Aim.earlier (h : 1 ≤ k) (t : k < i)
    (e : R = shell (X ∪ Y))
    (v : ∀ j ∈ Y, i < j → c j = 0 ∧ d j = 0) : Ends R c d i := by
  intro j m r
  have w : j ≠ 1 := (h.trans_lt (t.trans r)).ne'
  have z : j ≠ 0 := (Nat.zero_lt_of_lt (t.trans r)).ne'
  rw [e] at m
  simp only [shell,normal,mem_insert,mem_union] at m
  rcases (m.resolve_left w).resolve_left z with a|a
  · have y : j ∈ normal X := mem_insert_of_mem a
    exact ⟨p.top.2.2 _ y (t.trans r),p.zero _ y (t.trans r).le⟩
  exact v _ a r

theorem Aim.path (m : k ∈ X) (r : Chain X A (A k) P) (t : F) :
    Chain X A (c-t • d) (insert k P) := by
  apply Chain.step m _ _ r
  · simpa [p.zero _ p.top.1 le_rfl] using p.top.2.1
  intro j h e
  simp [p.top.2.2 j (mem_insert_of_mem h) e,p.zero j (mem_insert_of_mem h) e.le]

end Symbol
end NR15.Root.Flag
