import NR15.Root.Aim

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

variable (p : Aim X c d k) (m : Present (normal X) d)
include p m

theorem Aim.last (t : ∀ i ∈ Y, k < i → c i = 0 ∧ d i = 0) :
    Ends R c d k :=
  p.late t (s.lt (s.left (p.touched m))).le (s.all.trans (congrArg shell s.part))

theorem Aim.impulse (t : ∀ j ∈ Y, i < j → c j = 0 ∧ d j = 0)
    (v : i ∈ Y) (w : k < i) (n : c i ≠ 0) (u : d i = 0)
    (q : Chain X A d P) :
    Best R (Pair V A c d) (insert i (shell P)) :=
  s.impulse m q v (p.earlier (s.lt (s.left (p.touched m))).le w
    (s.all.trans (congrArg shell s.part)) t) n u

theorem Aim.pulse (t : ∀ j ∈ Y, i < j → c j = 0 ∧ d j = 0)
    (v : i ∈ Y) (w : k < i) (n : d i ≠ 0)
    (q : Chain X A (A k) P) :
    Best R (Pair V A c d) (insert i (shell (insert k P))) := by
  have f := p.earlier (s.lt (s.left (p.touched m))).le w (s.all.trans (congrArg shell s.part)) t
  let r := c i / d i
  have g : Present (normal X) (c - r • d) :=
    ⟨k,p.top.1,by simpa [p.zero _ p.top.1 le_rfl] using p.top.2.1⟩
  have e : Ends R d (c-r • d) i := by
    intro j t y
    obtain ⟨u,v⟩ := f _ t y
    simp [u,v]
  exact (s.impulse g (p.path (p.touched m) q r) v e n
    (by rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ n,sub_self])).unsub.swap

theorem Aim.fork (t : ∀ i ∈ Y, k < i → c i = 0 ∧ d i = 0)
    (q : Best R (Pair V A (A k) d) P) :
    Best R (Pair V A c d) (insert k P) ∧ k ∉ P := by
  have h := s.left (p.touched m)
  have a := p.last s m t
  have z := p.zero _ p.top.1 le_rfl
  exact ⟨a.best s.open_.dag h (s.open_.sub h) p.top.2.1 z q,
    (q.ok.below s.open_.dag q.sub (a.lower s.open_.dag h z)).notMem⟩

end Symbol
end NR15.Root.Flag
