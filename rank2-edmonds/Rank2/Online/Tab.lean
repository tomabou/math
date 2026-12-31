import Rank2.Online.Listing
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Nat

/-! Array construction, including executable index generation and balancing.
The empty-table case needs one additive allowance for the constructor. -/
set_option autoImplicit false
namespace Rank2.Online
variable {I K : Type} {A B : Wire} {N a b c d u n : ℕ}

theorem listCost_rate (h : n ≤ N) : listCost b n ≤ (b*(n+1))*rate N := by
  have hs : 512 * limit n ≤ rate N :=
    Nat.mul_le_mul (by decide) (limit_mono h)
  rw [listCost,Nat.mul_assoc b (n+1),Nat.mul_comm (n+1)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hs)

variable [Fintype I]

def mass (w : I → ℕ) := ∑ i, (w i + 2)

theorem mass_eq (w : I → ℕ) : mass w = ∑ i, w i + Fintype.card I * 2 := by
  simp [mass,Finset.sum_add_distrib]

theorem card_mass (w : I → ℕ) : Fintype.card I ≤ mass w := by rw [mass_eq];omega

theorem le_mass (w : I → ℕ) (i : I) : w i ≤ mass w := by
  exact (Nat.le_add_right _ 2).trans
    (Finset.single_le_sum (f:=fun i => w i+2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

namespace Credit

theorem all {x w : I → ℕ} (h : ∀ i, Credit N c a (w i) (x i)) :
    (∑ i, x i) ≤ (c * (∑ i, w i) + Fintype.card I*a)*rate (N+mass w) := by
  have hs : ∀ i, x i ≤ (c*w i+a)*rate (N+mass w) := fun i =>
    (h i).trans (Nat.mul_le_mul_left _ (rate_mono (Nat.add_le_add_left (le_mass _ i) _)))
  have ht := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hs i)
  simpa [← Finset.sum_mul,Finset.sum_add_distrib,← Finset.mul_sum] using ht

theorem tab {x w : I → ℕ} (h : ∀ i, Credit N c a (w i) (x i))
    (hc : a+b ≤ c) (hu : u ≤ (∑ i, x i) + listCost b (Fintype.card I)) :
    Credit N c b (mass w) u := by
  unfold Credit
  apply hu.trans
  have hm := listCost_rate (b:=b) ((card_mass w).trans (Nat.le_add_left (mass w) N))
  apply (Nat.add_le_add (all h) hm).trans
  rw [← Nat.add_mul]
  apply Nat.mul_le_mul_right
  have he := Nat.mul_le_mul_left (Fintype.card I) hc
  rw [Nat.mul_add,Nat.mul_comm (Fintype.card I) b,Nat.mul_comm (Fintype.card I) c] at he
  rw [mass_eq,Nat.mul_add c,← Nat.mul_assoc c,Nat.mul_succ b]
  omega

end Credit
variable [Address I] [Listing I]

theorem collect_sim {f : I → Run (Storage B K)} {g : I → Run (B K)}
    (h : ∀ i, Sim N c a B (f i) (g i)) (hc : a+Listing.fee I+1 ≤ c) :
    Sim N c (Listing.fee I+1) (Table I B) (Listing.collect f) (Run.tab g) := by
  let w := fun i => (g i).work
  refine ⟨⟨?_,fun i => ?_⟩,?_,?_⟩
  · exact (Listing.depth f).trans (limit_mono ((card_mass w).trans (Nat.le_add_left _ N)))
  · rw [Listing.read]
    exact (h i).rep.mono (Nat.add_le_add_left (le_mass w i) _)
  · rw [Listing.collect_peak]
    simp only [Run.tab,(h _).peak]
  · exact Credit.tab (fun i => (h i).paid) (by omega) (Listing.collect_work f)

namespace EC
@[macro_inline] def tab {p : I → Code A B} (e : ∀ i, EC (p i) c a)
    (hc : a+Listing.fee I+1 ≤ c := by decide) :
    EC (Code.tab p) c (Listing.fee I+1) where
  run h x := Listing.collect fun i => (e i).run h x
  ok := fun h _ _ hx => collect_sim (fun i => (e i).ok h hx) hc
  same := fun h g x => Listing.same fun i => (e i).same h g x

end EC
end Rank2.Online
