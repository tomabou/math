import NR15.Retest.Read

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

def ShowAt (S : Finset ℕ) (B : Mem Bool) (i hi : ℕ) :=
  ∀ j ∈ Ico i hi, B j = true ↔ j ∈ S

def billAt (S : Finset ℕ) (L w : Mem ℕ) (t : ℕ) (p : Mem ℕ) :=
  marked (want w t p) (rest S L)

theorem Cut.play (D : DAG S H w e) (ht : 0 < t) (c : Cut S o w e hit t p L K i)
    (r : Results S w e hit o) (s : Trail S w e t p) (y : Supplied S w e hit t p L b₀)
    (v : B i = true ↔ i ∈ S) (l : i < hi) :
    ∃ f n, Dig hi (law w e b₀ t p B) (i,0,K) (i+1,0,f) n ∧
      n ≤ billAt S L w t p i + 1 ∧ Cut S o w e hit t p L f (i+1) := by
  by_cases h₀ : B i = true ∧ K i = 0
  · obtain ⟨f,n,q,m,z⟩ := c.go D ht r s y (v.mp h₀.1) h₀.2 h₀.1 l 0 (Nat.zero_le _)
      (by simp)
    refine ⟨f,n,q,?_,z⟩
    rw [billAt,marked,ite_eq_left (c.2.2.2 (mem_filter.mpr ⟨v.mp h₀.1,h₀.2⟩))]
    exact m
  refine ⟨K,1,.cons (show inRange hi (i,0,K) = true from decide_eq_true l) ?_,by omega,
    c.omit D r (fun z g => h₀ ⟨v.mpr z,g⟩)⟩
  change Dig hi _ (law w e b₀ t p B _) _ 0
  simp only [law,Bool.and_eq_true,decide_eq_true_eq,ite_eq_right h₀]
  exact .nil _

theorem Cut.dig (D : DAG S H w e) (ht : 0 < t)
    (r : Results S w e hit o) (s : Trail S w e t p) (y : Supplied S w e hit t p L b₀)
    {i : ℕ} {K : Mem ℕ} (c : Cut S o w e hit t p L K i)
    (v : ShowAt S B i hi) (l : i ≤ hi) :
    ∃ f n, Dig hi (law w e b₀ t p B) (i,0,K) (hi,0,f) n ∧
      n ≤ load (Ico i hi) (billAt S L w t p) + (hi-i) ∧ Cut S o w e hit t p L f hi := by
  rcases l.eq_or_lt with z|z
  · subst i;exact ⟨K,0,.nil _,Nat.zero_le _,c⟩
  obtain ⟨j,k,u,l₀,c₀⟩ := c.play D ht r s y (v _ (mem_Ico.mpr ⟨le_rfl,z⟩)) z
  obtain ⟨f,n,q,l₁,c₁⟩ := c₀.dig D ht r s y
    (fun _ g => v _ (mem_Ico.mpr ⟨(Nat.le_succ _).trans (mem_Ico.mp g).1,(mem_Ico.mp g).2⟩)) z
  exact ⟨f,k+n,u.trans q,by rw [load_next z];omega,c₁⟩
termination_by hi-i

structure Interval (S : Finset ℕ) (B : Mem Bool) (w : Mem ℕ) (n lo hi : ℕ) : Prop where
  opened : ShowAt S B lo hi
  within : S ⊆ Ico lo hi
  order : lo ≤ hi
  stop : hi ≤ n
  cut : ∀ i ∈ S, w i ≤ 4*n

theorem Cut.complete (b : Interval S B w n lo hi) (r : Cut S o w e hit t p L K hi) :
    Good S o K ∧ rest S K ⊆ rest S L ∧ Exhaust S w t p K ∧ Read S w e hit t p K := by
  have c (i) (g : i ∈ S) := r.2.1 i g (mem_Ico.mp (b.within g)).2
  refine ⟨r.1,r.2.2.2,fun i g => (c _ g).1,?_⟩
  exact fun i h => (c _ (mem_filter.mp h).1).2 (mem_filter.mp h).2


end NR15.Sponsor
