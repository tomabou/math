import NR15.Root.ReplayPath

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

def absorb (u : ℕ → ℕ) (i j : ℕ) := fun k => if u k = i then j else u k

theorem cell_in (u : ℕ → ℕ) (i j k : ℕ) :
    cell X u k ⊆ cell X (absorb u i j) k :=
  fun _ p => mem_cell.mpr ⟨(mem_cell.mp p).1,by unfold absorb; rw [(mem_cell.mp p).2]⟩

structure Chief (N : Finset ℕ) (u : ℕ → ℕ) (i : ℕ) : Prop where
  mem : i ∈ N
  fixed : u i = i

theorem Chief.leader (r : Heads N u) (m : i ∈ N) : Chief N u (u i) :=
  ⟨r.mem _ m,r.fixed _ m⟩

theorem Heads.absorb' (p : DP.Heads N u) (m : Chief N u j) (q : j < i) :
    DP.Heads N (absorb u i j) := by
  constructor
  · intro k t
    unfold absorb; split
    · exact m.mem
    exact p.mem _ t
  · intro k t
    by_cases y : u k = i
    · simp [absorb,y,m.fixed,q.ne]
    simp [absorb,y,p.fixed _ t]
  intro k t
  unfold absorb
  split
  next g => exact q.le.trans (g ▸ p.low _ t)
  exact p.low _ t

theorem Registry.attach (h : Registry R V X Y N A u) (q : j < i)
    (m : Chief N u j) (c : ∃ t, Line R (cell X u j) (A j) (A i) t) :
    Registry R V X Y N A (absorb u i j) := by
  refine ⟨Heads.absorb' h.toHeads m q,h.board,h.transit,h.visible,h.upper,?_⟩
  intro k n
  obtain ⟨t,z⟩ := h.old _ n
  replace z := z.enlarge (cell_in u i j k)
  by_cases p : u k = i
  · obtain ⟨r,w⟩ := c
    have y : cell X u j ⊆ cell X (absorb u i j) k := by
      intro a v
      obtain ⟨g,l⟩ := mem_cell.mp v
      exact mem_cell.mpr ⟨g,by simp [absorb,l,m.fixed,q.ne,p]⟩
    rw [p] at z
    rw [show absorb u i j k = j by simp [absorb,p]]
    exact ⟨_,z.comp (w.enlarge y)⟩
  rw [show absorb u i j k = u k by simp [absorb,p]]
  exact ⟨_,z⟩

theorem Registry.attach_after (p : Registry R V X Y N A v)
    (n : j ∈ N) (q : v j < v i) (l : v i = i)
    (e : ∀ t ∈ X, u t = u j → v t = v j)
    (b : ∃ w ∈ N, v w = v j ∧ ∃ r, ∀ k ∈ R, k ∉ cell X u j →
      A w k = A i k - r * A j k) :
    Registry R V X Y N A (absorb v i (v j)) := by
  obtain ⟨w,y,t,r,f⟩ := b
  apply p.attach (q.trans_eq l) (Chief.leader p.toHeads n)
  obtain ⟨a,h⟩ := p.old _ y
  obtain ⟨b,k⟩ := p.old _ n
  simp only [cell,t] at h
  have u₀ : Line R (cell X v j) (A (v j)) (A i - r • A j) a := by
    intro s z b
    have o : s ∉ cell X u j := fun p => b (mem_cell.mpr
      ⟨(mem_cell.mp p).1,e _ (mem_cell.mp p).1 (mem_cell.mp p).2⟩)
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,← f _ z o]
    exact h _ z b
  rw [show cell X v (v j) = cell X v j by simp [cell,p.fixed _ n]]
  exact ⟨_,u₀.unsub k⟩

end Symbol
end NR15.Root.Flag
