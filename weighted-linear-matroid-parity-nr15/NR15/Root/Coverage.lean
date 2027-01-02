import NR15.Root.Sector

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Index
open NR53 NR15.DP NR15.Run Finset Flag.Symbol

variable {F : Type} [Field F] [DecidableEq F] {M N X Y D S T V : Finset ℕ}
  {i j k l n p q h : ℕ} {u v w : ℕ → ℕ} {a b d : Clan}

variable {g : Door} {W : Window}

variable {A B : Sites} {book : Book} {c : ℕ} {x : Page}

variable {s : Sector F}

def Probe (h : ℕ) (g : Door) (s : Sector F) (p n : ℕ) (book : Book) (y : Book × ℕ) (t : ℕ) :=
  (Job.cycle (issue F)).Runs ((args h g s p n,s.1),book,0) y t

theorem Catalog.lookup (q₀ : Catalog M A h v book c) (r : Valid M s)
    (r₀ : ∀ k ∈ M, Shows (A k) h g v) (p n : ℕ) :
    ∃ y j t b, Probe h g s p n book (y,j) t ∧
      Catalog M A h v y b ∧ Last ((coverage A s s.1).filter fun l => v l ≠ p) n j ∧
      t + (h+1)*b ≤ (h+1)*(c+2*s.1+1) := by
  suffices ∀ k ≤ s.1, ∃ y j t b,
      Job.Trace (Index.issue F) (args h g s p n) (book,0) k (y,j) t ∧
      Catalog M A h v y b ∧ Last ((coverage A s k).filter fun l => v l ≠ p) n j ∧
      t + (h+1)*b ≤ (h+1)*(c+2*k+1) by
    obtain ⟨y,j,t,b,e,l,m,f⟩ := this _ le_rfl
    exact ⟨_,_,_,_,e.run,l,m,f⟩
  intro k a
  induction k with
  | zero =>
    refine ⟨book,0,1,c,.nil,q₀,?_,by nlinarith⟩
    simpa [coverage] using Last.empty n
  | succ k ih =>
    obtain ⟨y,j,t,b,e,l,m,f⟩ := ih (by omega)
    obtain ⟨z,i,w,d,e',l',m',f'⟩ := l.issue r a r₀ p n j
    refine ⟨_,_,_,_,e.push e',l',?_,?_⟩
    · rw [coverage_succ,filter_union]; exact m.union m'
    nlinarith

theorem coverage_mem : i ∈ coverage A s n ↔ ∃ j < n, s.2.2 j ≠ 0 ∧ i ∈ A (s.2.1 j) := by
  simp only [coverage,mem_biUnion,mem_range,piece]
  refine exists_congr fun j => and_congr_right fun _ => ?_
  split <;> simp_all

theorem Valid.congr (t : Valid M s) (a : ∀ i ∈ M, A i = B i) :
    coverage A s s.1 = coverage B s s.1 := by
  ext i
  simp only [coverage_mem]
  exact exists_congr fun j => and_congr_right fun m =>
    and_congr_right fun h => by rw [a _ (t _ m h)]

theorem Valid.le (t : Valid M s) (m : M ⊆ N) : Valid N s := fun _ l s => m (t _ l s)

def mono (F : Type) [Field F] (i : ℕ) : Sector F := (1,fun _ => i,fun _ => 1)
theorem mono_valid (m : i ∈ M) : Valid M (mono F i) := fun _ _ _ => m

theorem mono_cover (A : Sites) (i : ℕ) : coverage A (mono F i) 1 = A i := by
  ext j
  simp [coverage_mem,mono]

end NR15.Root.Index
