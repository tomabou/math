import NR53.RankFileAnchor

/-! An address represents an arbitrary cut in a sparse old ranking. It need not itself be occupied. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.OrderTree.Log
open Finset
variable {H n j a u k r c b : ℕ} {S U : Finset ℕ}
  {A B E K : Finset (Fin n)} {x y i : Fin n} {ρ τ : Fin n → ℕ} {σ : Fin n → Bool}
  {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}
variable {t t' : Book} {d₀ : Edit} {q : Anchor} {bit : Bool}
open PriorityTree
variable {M : Board} {N T a₀ b₀ : ℕ} {b₁ : Bool} {K₁ : Finset (Fin n)}

def Cut (H : ℕ) (t : Book) (A : Finset (Fin n)) (ρ : Fin n → ℕ) (N a : ℕ) :=
  a < 2^H ∧ ∀ i ∈ A, key t i < a ↔ ρ i < N

theorem cut_zero (t : Book) (A : Finset (Fin n)) (ρ : Fin n → ℕ) (H : ℕ) :
    Cut H t A ρ 0 0 :=
  ⟨by positivity,fun _ _ => by simp⟩

theorem Shows.cut_here (d : Shows H S t σ A ρ) (v : x ∈ A) :
    Cut H t A ρ (ρ x) (key t x) :=
  ⟨d.view.file.small (d.valid x v),fun i u => d.order i u x v⟩

theorem Shows.cut_past (d : Shows H S t σ A ρ) (v : x ∈ A) :
    Cut H t A ρ (ρ x + 1) (key t x + 1) := by
  refine ⟨(Nat.succ_le_of_lt (d.stop x v)).trans_lt
    (d.view.file.small (mem_range.mpr d.count)),fun i u => ?_⟩
  simp only [Nat.lt_succ_iff,← not_lt,d.order x v i u]

theorem Shows.cut_last (d : Shows H S t σ A ρ) (h : ∀ i ∈ A, ρ i < N) :
    Cut H t A ρ N (tail t) :=
  ⟨d.view.file.small (mem_range.mpr d.count),fun i u => iff_of_true (d.stop i u) (h i u)⟩

/-! Add the two side counts at a physical cut to recover the exact number of active axes preceding the old rank. -/
def priorCount (H : ℕ) (t : Book) (a : ℕ) :=
  let z := inspect H t.1.1 a
  z.1.1 + z.2.1.1

theorem Shows.prior_side (d : Shows H S t σ A ρ) (h : Cut H t A ρ N a) (b : Bool) :
    priorTo (subsetAt t A σ b) t.1.1.1 a =
      #((A.filter fun i => ρ i < N).filter fun i => σ i = b) := by
  unfold priorTo
  have y : (subsetAt t A σ b).filter (fun i => t.1.1.1.2.1 i < a) =
      ((A.filter fun i => ρ i < N).filter fun i => σ i = b).image (handle t) := by
    ext x
    constructor
    · intro u
      obtain ⟨l,q⟩ := mem_filter.mp u
      obtain ⟨i,r,rfl⟩ := mem_image.mp l
      obtain ⟨g,c⟩ := mem_filter.mp r
      exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_filter.mpr ⟨g,(h.2 _ g).mp q⟩,c⟩,rfl⟩
    intro u
    obtain ⟨i,r,rfl⟩ := mem_image.mp u
    obtain ⟨g,c⟩ := mem_filter.mp r
    obtain ⟨p,l⟩ := mem_filter.mp g
    exact mem_filter.mpr ⟨mem_image.mpr ⟨_,mem_filter.mpr ⟨p,c⟩,rfl⟩,(h.2 i p).mpr l⟩
  rw [y]
  apply card_image_of_injOn
  exact d.inj.mono fun _ u => (mem_filter.mp (mem_filter.mp u).1).1

theorem Shows.prior_count (d : Shows H S t σ A ρ) (h : Cut H t A ρ N a) :
    priorCount H t a = #(A.filter fun i => ρ i < N) := by
  have p := d.view.inspect h.1
  rw [priorCount,p.1.prior,p.2.1.prior,d.prior_side h,d.prior_side h]
  simpa using card_filter_add_card_filter_not (s:=A.filter (fun i => ρ i < N))
    (p:=fun i => σ i = true)

/-! Two prefix counter queries give the exact population of the interval, including the case of gaps in the ranking. -/
def delta (H : ℕ) (t : Book) (a b : ℕ) := priorCount H t b - priorCount H t a

theorem Shows.delta_count (d : Shows H S t σ A ρ) (h : Cut H t A ρ N a)
    (l : Cut H t A ρ T b) :
    delta H t a b = #(A.filter fun i => N ≤ ρ i ∧ ρ i < T) := by
  rw [delta,d.prior_count h,d.prior_count l]
  rcases le_total N T with y|y
  · have j : A.filter (fun i => ρ i < N) ⊆ A.filter (fun i => ρ i < T) :=
      fun _ x => mem_filter.mpr ⟨(mem_filter.mp x).1,(mem_filter.mp x).2.trans_le y⟩
    rw [← card_sdiff_of_subset j]
    congr 1
    ext i
    simp only [mem_filter,mem_sdiff]
    by_cases z : i ∈ A
    · simp only [z,true_and]
      omega
    simp only [z,false_and]
  have j : A.filter (fun i => ρ i < T) ⊆ A.filter (fun i => ρ i < N) :=
    fun _ x => mem_filter.mpr ⟨(mem_filter.mp x).1,(mem_filter.mp x).2.trans_le y⟩
  rw [Nat.sub_eq_zero_of_le (card_le_card j)]
  exact (card_eq_zero.mpr (filter_false_of_mem fun _ _ h => (h.2.trans_le y).not_ge h.1)).symm

/-! Unit cost arithmetic implementation of the prefix and interval queries in logarithmic time. -/
section
variable {h₀ a₁ b₂ : X → ℕ} {t₀ : X → Book}

theorem paid_priorCount (h : Fixed F h₀) (t : Fixed F t₀) (a : Fixed F a₁) (x : I → X) :
    Paid F x (fun j => priorCount (h₀ (x j)) (t₀ (x j)) (a₁ (x j)))
      (fun j => (access (h₀ (x j)):ℝ)) := by
  have r := paid_inspect h t.fst.fst a x
  have v := Fixed.var (F:=F) (X:=Triple)
  exact r.thenFixed (v.fst.fst.inc v.snd.fst.fst) (access_budget _)

theorem paid_delta (h : Fixed F h₀) (t : Fixed F t₀) (a : Fixed F a₁) (b : Fixed F b₂)
    (x : I → X) :
    Paid F x (fun j => delta (h₀ (x j)) (t₀ (x j)) (a₁ (x j)) (b₂ (x j)))
      (fun j => (access (h₀ (x j)):ℝ)) := by
  have v := Fixed.var (F:=F) (X:=ℕ × ℕ)
  exact ((paid_priorCount h t b x).pair (paid_priorCount h t a x)).thenFixed
    (v.fst.dec v.snd) (access_budget _)

end

/-! A pure scalar descriptor of a skipped interval. It keeps the original file unchanged. An answer gives the new next index and, if inside, the axis's timestamp. -/

def address (t : Book) (i : ℕ) := loc t.1.1 (t.2.1 i)

/-! The range descriptor answers a primary timestamp question with two prefix differences in cost proportional to the height. -/
theorem fixed_address {t : X → Book} {i : X → ℕ} (u : Fixed F t) (v : Fixed F i) :
    Fixed F (fun x => address (t x) (i x)) :=
  u.fst.fst.fst.snd.fst.get (u.snd.fst.get v)

end NR53.OrderTree.Log
