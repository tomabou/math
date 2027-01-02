import NR15.Root.Shorten

/-! Heavy-path decomposition with sparse bilateral adjacency. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Spine
open NR53 NR15.Run Finset RangeCheck Chain
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {a n b : ℕ} {i j : I} {S T : Finset I}
  {U : Bool → Finset ℕ} {k : Bool → ℕ} {r : Bool → Index}
  {d : Many.Sides Bank} {x : Surface F} {δ : I → Finset I}
  {h : I → I} {o : Mem ℕ}


variable {A B : Finset ℕ} {q : Tables F} {l : Stack}
def renew (x : Surface F) (q : Tables F) (l : Stack) : Surface F :=
  ((x.1.1,q),(l,near x),x.2.2)
def expense (x : Surface F) (U : Bool → Finset ℕ) (A : Finset ℕ) :=
  ∑ i ∈ A, fee x U i

theorem Edit.through (p : Edit x U k d r A (chunks x)) (v : Stack.Lists l B)
    (u : B ⊆ A) (j : n ≤ l.1) : ∃ q, Edit x U k d r (A \ support (l.front n)) q ∧
    Sequence (fun v : JobAt F => chunks v.1) CutOne (x,l) n q
      (expense x U (support (l.front n))) := by
  induction n with
  | zero =>
    have h : support (l.front 0) = ∅ := by simp [support,Stack.front]
    rw [h,sdiff_empty,expense,sum_empty,Nat.cast_zero]
    exact ⟨_,p,.nil ..⟩
  | succ n ih =>
    obtain ⟨q,a,b⟩ := ih (by omega)
    obtain ⟨q',g,o⟩ := a.one (mem_sdiff.mpr ⟨u (v.get j),v.fresh j⟩)
    refine ⟨q',?_,?_⟩
    · rwa [Stack.front_succ,show A \ insert (l.2 n) (support (l.front n)) =
        (A \ support (l.front n)).erase (l.2 n) by ext; simp; grind]
    rw [Stack.front_succ,expense,sum_insert (v.fresh j),add_comm (fee x U _),Nat.cast_add]
    exact b.append o.1 o

theorem Edit.down (p : Edit x U k d r A (chunks x)) (v : Stack.Lists l B)
    (u : B ⊆ A) : ∃ q, Edit x U k d r (A \ B) q ∧
    Shorten (x,l) q (Engine.time (Chain.cap x) (expense x U B + 1)) := by
  obtain ⟨q,g,o⟩ := p.through v u le_rfl
  rw [show support (l.front l.1) = B from v.1] at g o
  refine ⟨q,g,?_⟩
  exact Sequence.pass (m:=fun v : JobAt F => v.2.1) o
    (Engine.time_pos _ (Nat.succ_pos _)) (Engine.time_ge _ (Nat.le_succ _))

theorem Edit.banks (p : Edit x U k d r A q) (l : Stack) :
    Chain.banks (renew x q l) U d r := fun c => (p c).2

end NR15.Root.DNS.Spine

