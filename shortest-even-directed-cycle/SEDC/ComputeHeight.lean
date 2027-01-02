import SEDC.ComputeBound
import WeightedEdmonds.Algorithm.Binary

/-!
# Space for the live sparse snapshot

The size of the bound uses only the number of labels, the fixed degree
and the height of the center. The support list, coefficient box and all
of the polynomials in the proof remain outside the machine state.
-/

noncomputable section
set_option autoImplicit false

namespace SEDC.Compute

open UCost WScaling WScaling.Polynomial MvPolynomial

variable {S : Spec} {X : Type} {χ : X → S.I} {E : Env S χ}
    {a d : ℕ} {n B : X → ℕ}

theorem lane_bits (hn : Bits E n) (d : ℕ) (hb : Bits E B) :
    Bits E (fun x => laneHeight (n x) d (B x)) := by
  have hc := (Bits.const 2).add (hn.mul hb)
  have hv := (Bits.const 2).add ((hn.mul (.const d)).mul hc)
  exact ((((hv.add (.const 2)).add (hn.mul (.const d))).add (.const 2)).add
    ((Bits.const (d+1)).mul hn)).add hv

variable [Work S] {q : (x : X) → _root_.RCost.Problem d (S.k (χ x))}

/-- A bound on the live center controls all packed states in the
signed-scaling protocol. -/
theorem width (hn : Small E (fun x => (q x).n)) (hh : Small E (fun x => (q x).h))
    (hb : Bits E B)
    (hc : ∀ x r p s θ, (q x).good r p s θ → ∀ i, hgt (S.H (χ x)) (θ i) ≤ B x)
    (hbin : ∀ x, Binary (q x).F) :
    UCost.RCost.Width E a (fun i => enc (S.H i)) q := by
  apply UCost.RCost.width_of_cells hn hh hb (lane_bits hn.bits d hb) hc
  intro x p s θ ht i α
  have hd (l : Fin (q x).n) : degreeOf l (q x).F ≤ d := by
    apply degreeOf_le_iff.mpr
    intro β hβ
    exact Int.ofNat_le.mp ((q x).bounded _ (terms_mem.mpr ⟨β,hβ,rfl⟩) l)
  exact cell_bound hd (hbin x) ht a p s i α

variable {g : (x : X) → Poly (n x) (S.k (χ x))}
    {θ : (x : X) → Fin (n x) → S.k (χ x)}
    {p : (x : X) → Weight (n x)} {s : (x : X) → State (n x) (S.k (χ x))}

/-- A live snapshot exposes its center and every stored sparse table entry. -/
theorem packed_input (hn : N E n) (hd : ∀ x i, degreeOf i (g x) ≤ d)
    (hbin : ∀ x, Binary (g x)) (hb : Bits E B)
    (hθ : ∀ x i, hgt (S.H (χ x)) (θ x i) ≤ B x)
    (hs : ∀ x, (s x).prec ≤ 2 * budget (n x) d)
    (hp : P E (fun x => _root_.RCost.pack (enc (S.H (χ x)))
      (_root_.RCost.view a d (g x) (p x) (s x) (θ x)))) :
    I E (fun x => (s x).mu) ∧ N E (fun x => (s x).prec.toNat) ∧
    UCost.RCost.Center E θ ∧ UCost.Sparse.Data E (fun x =>
      (_root_.RCost.view a d (g x) (p x) (s x) (θ x)).table) := by
  refine ⟨hp.fst, ⟨hp.snd.fst, ?_⟩, UCost.RCost.center_read hp hb hθ, ?_⟩
  · exact ((Small.const 2).mul ((hn.small.mul (.const d)).add (.const 1))).mono
      (fun x => _root_.RCost.cap_le (hs x))
  · exact UCost.RCost.table_read hn hp (lane_bits hn.small.bits d hb)
      (fun x => cell_bound (hd x) (hbin x) (hθ x) a (p x) (s x))

end SEDC.Compute

end
