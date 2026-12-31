import Rank2.Internal.Pending

/-! Amortization of the refinement. Pairs inside a part pay for
future comparisons when first separated. A successful probe consumes
its entire column permanently, apart from one marker per child. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut

def fees (n : ℕ) := if n = 0 then 1 else 3*n-1
def reserve (m w : ℕ) := (m+1)*(3*w+300)
def bill (m w n x : ℕ) := fees n*reserve m w + (x+n)*(n*(w+29))
def overhead (m w : ℕ) := m*(w+200)+100

namespace Bill

variable {m w n x y a b u v W : ℕ}

theorem charge (hn : n ≤ m) : overhead m w + 2 + m*7 + 2*(n*(w+29)) ≤ reserve m w := by
  unfold overhead reserve
  nlinarith [Nat.mul_le_mul_right w hn]

theorem empty (m w x : ℕ) : overhead m w ≤ bill m w 0 x := by
  have hh := charge (w := w) (show 0 ≤ m from Nat.zero_le _)
  simp only [bill,fees,ite_true,one_mul]
  omega

theorem split (hn : n ≤ m) (ha : 0 < a) (hb : 0 < b) (he : a+b = n)
    (hu : u ≤ y+b+1) (hv : v ≤ y+a+1)
    (hw : W+y*(n*(w+29)) ≤ 2+m*7+(x+1)*(n*(w+29))) :
    W + overhead m w + bill m w a u + bill m w b v ≤ bill m w n x := by
  have he' : fees n = fees a + fees b + 1 := by
    unfold fees
    split_ifs <;> omega
  have h₁ : (u+a)*(a*(w+29)) ≤ (y+n+1)*(a*(w+29)) := Nat.mul_le_mul_right _ (by omega)
  have h₂ : (v+b)*(b*(w+29)) ≤ (y+n+1)*(b*(w+29)) := Nat.mul_le_mul_right _ (by omega)
  have h₃ := charge (w := w) hn
  unfold bill
  rw [he']
  rw [← he] at h₁ h₂ h₃ hw ⊢
  linarith only [h₁,h₂,h₃,hw]

theorem push (hn : n ≤ m) (he : a+1 = n) (hu : u ≤ 2)
    (hw : W+0*(n*(w+29)) ≤ 2+m*7+(x+1)*(n*(w+29))) :
    W + overhead m w + bill m w a u ≤ bill m w n x := by
  have ht : fees a + 1 ≤ fees n := by
    unfold fees
    split_ifs <;> omega
  have h₀ := Nat.mul_le_mul_right (reserve m w) ht
  have h₁ : (u+a)*(a*(w+29)) ≤ (n+1)*(n*(w+29)) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
  have h₃ := charge (w := w) hn
  unfold bill
  linarith only [h₀,h₁,h₃,hw]

theorem total (hn : n ≤ m) (hx : x ≤ m) :
    bill m w n x ≤ (m+1)^2*(11*w+958) := by
  have ht : fees n ≤ 3*(m+1) := by unfold fees; split <;> omega
  have h₀ := Nat.mul_le_mul_right (reserve m w) ht
  have h₁ : (x+n)*(n*(w+29)) ≤ (2*(m+1))*((m+1)*(w+29)) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
  unfold bill
  unfold reserve at *
  linarith only [h₀,h₁]

end Bill

variable {V A : Type} [Finite V] [Monoid A] {G : Web V A} {p : Priority G}
    {P S X : Set V} {i z : V}

omit [Finite V] in
theorem remain_size :
    (remain P X S z).ncard ≤ X.ncard + (P \ S).ncard + 1 := by
  exact (Set.ncard_insert_le ..).trans (Nat.add_le_add_right (Set.ncard_union_le ..) _)

theorem split_size (h : Separates G P S) :
    0 < S.ncard ∧ 0 < (P \ S).ncard ∧ S.ncard + (P \ S).ncard = P.ncard := by
  refine ⟨(Set.ncard_pos ..).mpr h.left,(Set.ncard_pos ..).mpr h.right,?_⟩
  rw [Set.ncard_sdiff h.sub]
  have := Set.ncard_le_ncard h.sub
  omega

omit [Finite V] in
theorem shift_pending (hp : p.Base i z P) (hs : G.Split P) :
    Pending G (P \ {i}) (insert i {z}) := by
  have he : P \ (P \ {i}) = {i} := by
    ext x
    simp only [Set.mem_sdiff,Set.mem_singleton_iff]
    by_cases e : x = i <;> simp [e,hp.mem]
  have hh := (Pending.from_split hs hp).next hp.outside (Set.sdiff_subset (t := ({i} : Set V)))
  rwa [remain,he,Set.singleton_union,Set.insert_idem,Set.pair_comm] at hh

end Rank2.Internal.Cut

