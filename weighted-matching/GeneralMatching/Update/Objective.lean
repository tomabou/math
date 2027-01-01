import GeneralMatching.Update.Constraints

/-! L 倍した目的関数の係数リスト。符号付き実変数の試験と二成分の目的値を共用する。 -/
namespace GM
open Finset
noncomputable section

def firstPrice : Money →+ ℝ := ⟨⟨fun y => (ofLex y).1,rfl⟩,fun _ _ => rfl⟩
def secondPrice : Money →+ ℝ := ⟨⟨fun y => (ofLex y).2,rfl⟩,fun _ _ => rfl⟩

theorem money_eq {x y : Money} (h : firstPrice x = firstPrice y)
    (k : secondPrice x = secondPrice y) : x = y := ofLex.injective (Prod.ext h k)

namespace Move
open Twin

def gain (L : ℕ) (w : ℕ → ℕ) (i : ℕ) := (auxId i,(L:ℝ) - w i)
def pos (L : ℕ) (i : ℕ) := (varId i,(L:ℝ))
def neg (F : Tree) (L : ℕ) (i : ℕ) := (above F i,-(L:ℝ))

structure Target (F : Tree) (L : ℕ) (w : ℕ → ℕ) (d : Twin.Objective) : Prop where
  parts : ∃ a b c : Twin.Objective, Catalog F.R (gain L w) a ∧
    Catalog F.I (pos L) b ∧ Catalog F.I (neg F L) c ∧ d = a ++ b ++ c

variable {F : Tree} {G : Network} {c y : ℕ → Money} {l : Clauses}
  {q L : ℕ} {w : ℕ → ℕ} {d : Twin.Objective}

namespace Target

theorem value (h : Target F L w d) (z : ℕ → ℝ) :
    aim d z = (∑ i ∈ F.R, inc z i * ((L:ℝ)-w i)) - (∑ i ∈ F.I, dec F z i) * L := by
  obtain ⟨a,b,t,ha,hb,ht,rfl⟩ := h.parts
  unfold aim WM.Flow.effect
  simp only [List.map_append,List.sum_append,ha.sum,hb.sum,ht.sum,gain,pos,neg,inc,dec]
  rw [sum_sub_distrib,sub_mul,sum_mul,sum_mul]
  simp only [mul_neg,sum_neg_distrib]
  abel

theorem bounded (h : Target F L w d) (row : Rows F G c y l) (dy : Dual F G c y)
    {M} (m : Spans G M) : Bounded d l := by
  intro z hz
  have shift := row.homogeneous dy.vertices hz
  rw [h.value,sub_nonpos]
  apply le_trans _ (mul_le_mul_of_nonneg_right (shift.homogeneous dy.vertices dy.odd m)
    (Nat.cast_nonneg L))
  rw [sum_mul]
  exact sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg _)) (shift.inc _ hi)

theorem project (h : Target F L w d) (z : ℕ → Money) (f : Money →+ ℝ)
    (hf : ∀ d z, f (Twin.score d z) = aim d (fun i => f (z i))) :
    f (Twin.score d z) = ∑ i ∈ F.R, f (inc z i) * ((L:ℝ)-w i) -
      f (∑ i ∈ F.I, dec F z i) * L := by
  rw [hf,h.value,map_sum]
  simp only [inc,dec,map_sub]

theorem change (h : Target F L w d) {z z' : ℕ → Money}
    (eq : inc z = inc z') :
    Twin.score d z + L • (∑ i ∈ F.I, dec F z i) = Twin.score d z' + L • (∑ i ∈ F.I, dec F z' i) := by
  have one (f : Money →+ ℝ) (hf : ∀ d z, f (Twin.score d z) = aim d (fun i => f (z i))) :
      f (Twin.score d z + L • (∑ i ∈ F.I, dec F z i)) =
      f (Twin.score d z' + L • (∑ i ∈ F.I, dec F z' i)) := by
    rw [map_add,map_add,h.project z f hf,h.project z' f hf,eq,map_nsmul,map_nsmul,
      nsmul_eq_mul,nsmul_eq_mul]
    ring
  exact money_eq (one firstPrice (fun _ _ => rfl)) (one secondPrice (fun _ _ => rfl))

theorem upper (h : Target F L w d) (s : Size F G q) (b : L ≤ q)
    (weights : ∀ i ∈ F.R, w i ≤ q) :
    ∀ i ∈ d, i.1 < q ∧ |i.2| ≤ q ∧ ∃ k : ℤ, i.2 = (k:ℝ) := by
  obtain ⟨a,u,v,ha,hu,hv,rfl⟩ := h.parts
  intro i hi
  simp only [List.mem_append,ha.mem,hu.mem,hv.mem] at hi
  have hl : (L:ℝ) ≤ q := by exact_mod_cast b
  rcases hi with (⟨j,hj,rfl⟩|⟨j,hj,rfl⟩)|⟨j,hj,rfl⟩
  · have := s.node _ (F.roots hj)
    have hw : (w j:ℝ) ≤ q := by exact_mod_cast weights j hj
    refine ⟨show 2*j+1 < q by omega,?_,(L:ℤ)-w j,by simp [gain]⟩
    rw [abs_le]; simp only [gain]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) L,Nat.cast_nonneg (α:=ℝ) (w j)]
  · have := s.node _ hj
    exact ⟨show 2*j < q by omega,by simpa [pos] using hl,(L:ℤ),by simp [pos]⟩
  · exact ⟨above_small s.node hj,by simpa [neg] using hl,-(L:ℤ),by simp [neg]⟩

theorem shape (h : Target F L w d) (row : Rows F G c y l) (dy : Dual F G c y)
    {M} (m : Spans G M) (s : Size F G q) (b : L ≤ q) (weights : ∀ i ∈ F.R, w i ≤ q) :
    Shape q d l := by
  refine ⟨s.positive,row.labels,row.indices dy s,row.safe dy,?_,?_,h.upper s b weights,
    h.bounded row dy m⟩
  · rw [row.length]
    have := card_le_card F.roots
    have := card_le_card F.branch_sub
    have := card_le_card (outside_sub F G)
    have := s.room
    omega
  · obtain ⟨a,u,v,ha,hu,hv,rfl⟩ := h.parts
    rw [List.length_append,List.length_append,ha.length,hu.length,hv.length]
    have := s.room
    have := card_le_card F.roots
    omega

end Target
end Move
end
end GM
