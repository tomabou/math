import NR15.Tier.OABlock
/-! Dynamic suffix table. For each coordinate record one optimal
continuation, or a proof that no continuation is possible. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.OA
open NR53 NR53.Skew Matrix Finset NR15.Root.Schur
open NR15.Root.Flag NR15.Root.DNS NR15.Root.DNS.Spine
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I} {ρ ι κ : I → ℕ}
  {S T Q U X Y Z : Finset I} {f c g x y : I → F} {i j : I}
  {A B C : Sequence I F} {v : Note I F}

abbrev Routes (I : Type) := I → Option (Finset I)
def Update (K : Matrix I I F) (A : Sequence I F) (P Q : Routes I) :=
  ∀ i, (Lost (K i) A ∧ Q i = P i) ∨ ∃ v, Earliest (K i) A v ∧ Q i = some v.2

structure Tape (K : Matrix I I F) (h : I → I) (T : Finset I) (f : I → F)
    (ρ ι : I → ℕ) (B : Sequence I F) (P : Routes I) : Prop where
  flag : Highest h ρ ι (Realizes K h T f) B
  rows : Rows T B
  next : ∀ i, Probe K h T f ρ ι i (P i)

variable {P R : Routes I}

def start (f : I → F) : Routes I := fun i => if f i = 0 then none else some ∅

theorem empty (w₀ : Stars K h) (m : ∀ i ∈ T, f i = 0) (s : StarOrder h ι) :
    Tape K h T f ρ ι [] (start f) := by
  have a : Highest h ρ ι (Realizes K h T f) [] := by
    refine ⟨s,⟨?_,?_,?_⟩,?_⟩
    · rintro g _ X ⟨x,⟨⟨q,l₀,n₀⟩,y⟩,u⟩
      -- The two-probe test on a nonempty choice is flat.
      obtain ⟨l,w,d⟩ := y.witness (flat_choice w₀ l₀ n₀)
      exact d ((dotProduct_comm f l).trans ((dot_on (b:=0) (w.1.mono q) m).trans (dotProduct_zero _)))
    all_goals intro _ _ _ q; simp at q
  exact ⟨a,Rows.nil _ _ _,fun i => probe_last a (by simp [Lost])⟩

theorem Tape.change (q : Tape K h T f ρ ι B P) (o : StarOrder h κ)
    (u : Aligned T ι κ) : Tape K h T f ρ κ B P :=
  ⟨rebase q.flag o u,q.rows,fun i => transfer u (q.next i)⟩

theorem keep {p : Option (Finset I)}
    (a : Probe K h T f ρ ι i p) (t : Front K h S T f ρ ι A)
    (u : Lost (K i) A) : Probe K h (S ∪ T) f ρ ι i p := by
  have right (Z) (b : Ends K h (S ∪ T) f i Z) : Ends K h T f i Z :=
    b.imp_right fun y => drop_win y (t.miss _ u Z y)
  cases p with
  | none => exact fun Y e => a Y (right _ e)
  | some Y =>
    rw [Probe] at a
    exact ⟨a.1.imp_right fun w => lift_win w subset_union_right,
      fun Z q z => a.2 Z q (right _ z)⟩

theorem Tape.attach (q : Tape K h T f ρ ι B P)
    (d : Disjoint S T) (t : Front K h S T f ρ ι A)
    (m : Rows S A) (k : Update K A P R) : Tape K h (S ∪ T) f ρ ι (A ++ B) R := by
  have z := compose t q.flag
  refine ⟨z,m.append q.rows d,?_⟩
  intro i
  rcases k i with ⟨l,u⟩|⟨v,⟨L,D,e,u,w⟩,a⟩
  · rw [u]
    exact keep (q.next i) t l
  rw [a]
  exact probe_first z (B:=L) (C:=D ++ B) (by rw [e,List.append_assoc,List.cons_append]) u w

end NR15.Tier.OA
