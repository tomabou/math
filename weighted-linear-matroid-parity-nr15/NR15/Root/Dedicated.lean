import NR15.Root.Symbolic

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

variable (s : Scene R V X Y A)
include s

theorem Scene.short : Triangle (shell X) V A := fun _ t _ q => s.open_.dag _ t _ (s.sub q)

theorem Scene.high (h : i ∈ shell X) (t : 1 < i) : i ∈ X := by
  simp only [shell,normal,mem_insert] at h
  rcases h with rfl|rfl|v <;> omega

theorem Scene.path (c : Chain X A a P) (q : Present (normal X) a) :
    Best (shell X) (Pair V A a (pulse F)) (shell P) := by
  induction c with
  | @done a z =>
    obtain ⟨i,m,k⟩ := q
    obtain rfl := (mem_insert.mp m).resolve_right fun n => k (z _ n)
    rw [show shell ∅ = {0,1} by ext; simp [shell,normal]; tauto]
    refine ⟨by simp [Finset.subset_iff,shell,normal],source_pair (V:=V) (A:=A) s.first s.zero s.one k
      (by simp [pulse]) (by simp [pulse]),?_⟩
    intro Q t h i m n
    have u : 1 < i := by simp at n; omega
    have v := h.below s.short t (i:=2) (fun j a q =>
      ⟨z j (s.high a q),by simp [pulse,show j ≠ 1 by omega]⟩)
    exact False.elim ((v _ m).not_ge u)
  | @step a i P m d n h ih =>
    have l := s.lt (s.left m)
    have im : i ∈ shell X := mem_insert_of_mem (mem_insert_of_mem m)
    have o : Ends (shell X) a (pulse F) i := by
      intro j t u
      exact ⟨n _ (s.high t (l.trans u)) u,by simp [pulse,(l.trans u).ne']⟩
    rw [show shell (insert i P) = insert i (shell P) by ext; simp [shell,normal]; tauto]
    exact o.best s.short (s.left m) im d (by simp [pulse,l.ne']) (ih (s.seen _ m))

theorem Scene.special (m : Present (normal X) a) (n : Present R b)
    (z : Vanish (normal X) b) (c : Chain X A a P) (d : Chain Y A b Q) :
    Best R (Pair V A a b) (shell P ∪ Q) := by
  apply Best.swap
  have u := (s.path c m).swap
  rw [← s.without] at u
  exact restore s.right (s.right.trans s.open_.sub) s.bound (s.line z) u
    (d.best s.open_.dag (s.right.trans s.open_.sub) s.right s.open_.live s.bound (s.line z) n)

theorem Scene.dedicated (m : Present (normal X) a) (n : i ∈ Y)
    (c : Chain X A a P) :
    Best R (Pair V A (A i) a) (shell P) := by
  have z (j) (v : j ∈ V) : A i j = 0 :=
    s.lone _ n _ (s.open_.sub v) (fun e => s.one (e ▸ v))
  have v : Vanish (normal X) (A i) := by
    intro j t
    rcases mem_insert.mp t with h|h
    · subst j; exact s.lone _ n _ s.first (by decide)
    exact z _ (s.left h)
  simpa using (s.special m (s.open_.live _ (s.right n)) v c
    (.done (fun _ t => z _ (s.right t)))).swap

theorem Scene.impulse (m : Present (normal X) b) (c : Chain X A b P) (n : i ∈ Y)
    (q : Ends R a b i) (w : a i ≠ 0) (t : b i = 0) :
    Best R (Pair V A a b) (insert i (shell P)) :=
  q.best s.open_.dag (s.right n) (s.open_.sub (s.right n)) w t (s.dedicated m n c)

end Symbol
end NR15.Root.Flag
