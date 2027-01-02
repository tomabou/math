import NR15.Retest.Sweep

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

def inRange (hi : ℕ) (s : Line) := decide (s.1 < hi)

abbrev Dig (hi : ℕ) (f : Line → Line) : Line → Line → ℕ → Prop :=
  Hike (fun _ => inRange hi) (fun _ => f) ()

theorem Cut.go (D : DAG S H w e) (ht : 0 < t) (c : Cut S o w e hit t p L K i)
    (r : Results S w e hit o) (s : Trail S w e t p) (y : Supplied S w e hit t p L b₀)
    (v : i ∈ S) (u : K i = 0) (a₀ : B i = true) (l : i < hi) (j : ℕ)
    (le : j ≤ want w t p i) (no : ∀ k < j, look e hit K i k = false) :
    ∃ f n, Dig hi (law w e b₀ t p B) (i,j,K) (i+1,0,f) n ∧
      n+j ≤ want w t p i + 1 ∧ Cut S o w e hit t p L f (i+1) := by
  have h₀ : inRange hi (i,j,K) = true := decide_eq_true l
  have eq : law w e b₀ t p B (i,j,K) = jump w t p i j K (look e b₀ K i j) := by
    simp [law,a₀,u]
  rcases le.eq_or_lt with m|m
  · have h₁ : answer w t p i = 0 ∨ answer w t p i = o i+1 := by
      unfold answer;split
      next h =>
        have l₀ : w i ≤ top t p i := (Nat.le_div_iff_mul_le ht).mpr (by rwa [mul_comm])
        rw [want,min_eq_left (by omega : w i ≤ top t p i + 1)] at m
        have z : o i = 0 := by
          by_contra n
          have f := c.2.1.first D s c.1 r v (k:=j) (by omega) no n
          have := r.le _ v;omega
        simp [z]
      exact .inl rfl
    refine ⟨_,1,.cons h₀ ?_,by omega,c.put D u h₁
      ⟨fun a => by simp [answer,a],fun _ k y => no k (by omega)⟩⟩
    change Dig hi _ (law w e b₀ t p B _) _ 0
    rw [eq,jump,ite_eq_right m.not_lt]
    exact .nil _
  have val : look e b₀ K i j = look e hit K i j := by
    unfold look;split
    next z => exact y _ (c.2.2.2 (mem_filter.mpr ⟨v,u⟩)) _ m z
    rfl
  rw [jump,ite_eq_left m,val] at eq
  cases test : look e hit K i j with
  | true =>
    have x := m.trans_le (show want _ _ _ _ ≤ w i from min_le_left ..)
    obtain ⟨o₀,o₁⟩ := r.value v x (c.1.sound D v x test)
    have l₀ : j ≤ top t p i := Nat.le_of_lt_succ (m.trans_le (min_le_right ..))
    have y₀ := c.2.1.first D s c.1 r v l₀ no o₀.ne'
    refine ⟨_,1,.cons h₀ ?_,by omega,c.put D (m:=j+2) u (.inr (by omega))
      ⟨by omega,fun k => (by omega)⟩⟩
    change Dig hi _ (law w e b₀ t p B _) _ 0
    rw [eq,test];exact .nil _
  | false =>
    obtain ⟨f,n,z,x,u₀⟩ := c.go D ht r s y v u a₀ l (j+1) m (fun k h => by
      rcases (Nat.le_of_lt_succ h).eq_or_lt with g|g
      · exact g ▸ test
      exact no _ g)
    refine ⟨f,n+1,.cons h₀ ?_,by omega,u₀⟩
    change Dig hi _ (law w e b₀ t p B _) _ n
    rw [eq,test];exact z
termination_by want w t p i - j


end NR15.Sponsor
