import NR53.Surplus

/-! P.1.4–P.1.6. A pointwise inequality replaces separate leaf
and degree-two counts. Here n is the original number of rows (2R). -/
set_option autoImplicit false
namespace NR53
open Finset Locations
variable {v m n h : ℕ} {x : Sites v} {z : Fin v → ℕ}
namespace Sites

def eligible (x : Sites v) (z : Fin v → ℕ) (k : Fin v) : ℕ :=
  if x.deg k ≤ 2 ∧ x.load k = x.deg k ∧ x.load k ≤ z k+1 then 1 else 0

theorem count_eligible (a : x.Reduced m) (many : 1 < v)
    (capacity : ∀ k, z k ≤ x.deg k) (part : ∀ k, z k ≤ x.load k) (mass : ∑ k, z k = h)
    (axes : m = n+h+h) (ex : ∑ k, x.excess k ≤ n) :
    2*v+4 ≤ 4*(∑ k, x.eligible z k) + 2*n + h := by
  have point (k) :
      6 + z k ≤ 2*x.deg k + 4*x.eligible z k + x.load k + x.excess k := by
    have l := a.positive many k
    have d := a.short k
    have p := a.parity k
    have b := capacity k
    have c := part k
    unfold eligible excess
    split <;> omega
  have s := sum_le_sum (s := univ) (fun k _ => point k)
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,mass,a.mass] at s
  have := a.degree
  omega

theorem enough_eligible (a : x.Reduced m) (edges : h < v)
    (capacity : ∀ k, z k ≤ x.deg k) (part : ∀ k, z k ≤ x.load k) (mass : ∑ k, z k = h)
    (axes : m = n+h+h) (ex : ∑ k, x.excess k ≤ n) :
    2*h < 5*n ∨ v ≤ 64*(x.group (x.eligible z)).card := by
  by_cases many : 1 < v
  · have e := count_eligible a many capacity part mass axes ex
    have upper : (∑ k ∈ x.group (x.eligible z), x.eligible z k) ≤
        (x.group (x.eligible z)).card := by
      calc
        _ ≤ ∑ _ ∈ x.group (x.eligible z), 1 :=
          sum_le_sum (fun _ _ => by unfold eligible; split <;> omega)
        _ = _ := by simp
    have := x.double_group (x.eligible z)
    omega
  · have := a.active; omega
end Sites

namespace Cleared
variable {F : Type} [Field F] {p e : ℕ} {A : Mat F m p} {D : Prices m e}
  {B Z : Selection p} {w : Fin p → ℤ} {P : Selection m} {G : Locations m e v}

def pick (G : Locations m e v) (P : Selection m) :=
  (G.nodes univ).group ((G.nodes univ).eligible (G.nodes P).load)

theorem stop_or_many (a : Cleared A w D B P Z) (g : G.Fits D)
    (red : (G.nodes univ).Reduced m) (size : D.live.card+1 = v)
    (axes : m = n+P.card+P.card) (extra : Z ⊆ B) (num : Z.card = P.card) :
    2*P.card < 5*n ∨ v ≤ 64*(pick G P).card := by
  have eq := a.basis.2
  have t := card_sdiff_add_card_eq_card extra
  exact Sites.enough_eligible red (by have := a.edges; omega) (a.local_capacity g)
    (fun k => card_le_card (filter_subset_filter _ (subset_univ P))) (sum_piece_card G.site P) axes (a.surplus g |>.trans (by omega))

end Cleared
end NR53
