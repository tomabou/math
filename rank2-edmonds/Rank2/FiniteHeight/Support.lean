import Rank2.FiniteHeight.Exact

/-! The finite witnesses mention only their designated input coordinates.
Replacing all other coordinates by zero before seeking a certificate is
therefore safe, even if arbitrary unused variables are present. -/
set_option autoImplicit false
namespace Rank2.Synth.FiniteHeight
variable {K : Type} [Field K] {x y : ℕ → K} {l : List Tm} {d b : ℕ} {s : Tm}

def Agree (x y : ℕ → K) (l : List Tm) := ∀ t ∈ l, t.eval x = t.eval y

theorem Agree.signed (ha : Agree x y l) : Agree x y (signed l) := by
  intro t ht
  obtain ⟨u,hu,he⟩ := mem_signed.mp ht
  rcases he with rfl|rfl
  · exact ha _ hu
  · simp [Tm.eval,ha _ hu]

theorem Agree.pairs (ha : Agree x y l) (b : ℕ) : Agree x y (pairs l b) := by
  intro u hu
  simp only [FiniteHeight.pairs,List.mem_flatMap] at hu
  obtain ⟨s,hs,t,ht,he⟩ := hu
  split at he
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl <;> simp [Tm.eval,ha _ hs,ha _ ht]
  · obtain rfl := List.mem_singleton.mp he
    simp [Tm.eval,ha _ hs,ha _ ht]

theorem agreement (hxy : ∀ i, i < d → x i = y i) (b : ℕ) :
    Agree x y (terms d b) := by
  induction b with
  | zero =>
    apply Agree.signed
    intro t ht
    simp only [layer,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl <;> rfl
  | succ b ih =>
    apply Agree.signed
    intro t ht
    simp only [layer,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
      List.mem_map,List.mem_range] at ht
    rcases ht with ((rfl|rfl)|⟨i,hi,rfl⟩)|ht
    · rfl
    · rfl
    · exact hxy _ hi
    · exact ih.pairs (b+1) _ ht

theorem padded [DecidableEq K] (hxy : ∀ i, i < d → x i = y i)
    (hy : ∀ i, d ≤ i → y i = 0) (h : Fraction y b (s.eval x)) :
    (finiteProbe d b s).holds x := by
  have ha := agreement hxy b
  obtain ⟨q,hq,hd,hn⟩ := h
  obtain ⟨v,hv,hl,hw,hv'⟩ := represent hy hd
  obtain ⟨u,hu,hm,ht,hu'⟩ := represent hy hn
  refine finiteProbe_iff.mpr ⟨u,hu,v,hv,fractionTest_iff.mpr ⟨⟨hm,hl,ht,hw⟩,?_,?_⟩⟩
  · rwa [ha _ hv,hv']
  · rw [ha _ hu,ha _ hv,hv',hu']

end Rank2.Synth.FiniteHeight
