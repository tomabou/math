import NR15.Retest.Batch

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Sponsor

open NR53 NR15.Run NR15.WP NR15.WP.Union Finset
variable {F X Y Z : Type} [Field F] [DecidableEq F]
  {n h i j k m l t u v r s : ℕ} {S H U V : Finset ℕ} {x : X}
  {w p q d f g : Mem ℕ} {e : ℕ → ℕ → ℕ} {a : Mem Bool}
  {b c : Pin}
variable {D : SetUp S H w e n h t a} {C : Cache S H w e n h t p b}
variable {lo hi M : ℕ} {O : Finset ℕ}
variable {R : Probe F X}
variable {o L K J : Mem ℕ} {hit : ℕ → ℕ → Bool} {Y₀ : Type} {y : Y}
  {z : Z} {B : Mem Bool}
variable {b₀ : ℕ → ℕ → Bool}
variable {A : Test F Y} {α β γ δ τ : ℝ}
variable {pay : Row (Request X) Y} {v₀ v₁ : Job X} {σ : Setup X}
variable {D₀ : Ready S H w o hit R A pay σ τ}

theorem start_small (z : n < 2^h) : startRate n ≤ 2^(2*h + 4) := by
  rw [pow_add,mul_comm 2 h,pow_mul,sq]
  have y : n*n < 2^h*2^h := Nat.mul_self_lt_mul_self z
  unfold startRate
  norm_num;omega

theorem Works.empty (D : DAG S H w e) (u : Works S w o 0 L) :
    ∀ i ∈ S, L i = o i+1 := by
  intro i v
  apply u.1 _ v
  intro l
  have y := u.2
  rw [zero_mul,load_sum (rest S L) w i (mem_filter.mpr ⟨v,l⟩)] at y
  have := D.length _ v;omega

namespace Ready
variable (D₀ : Ready S H w o hit R A pay σ τ)
include D₀

theorem walk (g : Works S w o t L) (z : t ≤ 2^m) :
    ∃ K, ∃ k : ℕ, Walk (order R A pay) (σ,t,L) (σ,0,K) (k*τ) k ∧ k ≤ m+1 ∧
      Works S w o 0 K := by
  induction m generalizing t L with
  | zero =>
    rw [pow_zero] at z
    rcases t with _|t
    · exact ⟨L,0,by simpa using Walk.nil (p:=order R A pay) (σ,0,L),by omega,g⟩
    obtain ⟨K,a₀,b₀⟩ := D₀.advance (by omega) g
    have : t = 0 := by omega
    subst t
    exact ⟨K,1,by simpa [halve] using Walk.one a₀,by omega,b₀⟩
  | succ m ih =>
    by_cases b₀ : t = 0
    · subst t;exact ⟨L,0,by simpa using Walk.nil (p:=order R A pay) (σ,0,L),by omega,g⟩
    obtain ⟨K,f,h₀⟩ := D₀.advance (by omega) g
    have q : halve t ≤ 2^m := by rw [pow_succ] at z; unfold halve;split <;> omega
    obtain ⟨J,k,v,n,u⟩ := ih h₀ q
    refine ⟨J,k+1,?_,by omega,u⟩
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact .cons f v

theorem complete :
    ∃ K, invoice R A pay σ K (limit σ*τ+1) ∧ ∀ i ∈ S, K i = o i+1 := by
  obtain ⟨K,k,v,u,g⟩ := D₀.walk D₀.initial (start_small D₀.dag.depth)
  have z : k ≤ limit σ := by unfold limit;omega
  have p := zero_le_one.trans D₀.pos
  exact ⟨K,⟨le_add_of_nonneg_left (by positivity),_,
    ⟨k,_,v,z,rfl,add_le_add_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr z) p) _⟩,rfl⟩,
    g.empty D₀.dag.toDAG⟩
end Ready


end NR15.Sponsor
