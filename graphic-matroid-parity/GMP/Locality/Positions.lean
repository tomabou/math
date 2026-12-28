import GMP.Locality.Cardinality

/-! From a set of input addresses to a certificate on pairs of edges. -/

namespace GMP.Execution.Locality.Joining

open Finset

variable {L V : Type} [DecidableEq V] [Fintype L] [Fintype V]

abbrev Endpoint (L : Type) := (L × Bool) × Bool

def value (e : L × Bool → V × V) (p : Endpoint L) : V :=
  if p.2 then (e p.1).2 else (e p.1).1

def covered (address : Endpoint L → ℕ) (s : Finset ℕ) : Finset (Endpoint L) :=
  univ.filter fun i => address i ∈ s

theorem covered_size {address : Endpoint L → ℕ} (inj : Function.Injective address)
    (s : Finset ℕ) : (covered address s).card ≤ s.card := by
  have sub : (covered address s).image address ⊆ s := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
    exact (mem_filter.mp hi).2
  have size := card_le_card sub
  rwa [card_image_of_injective _ inj] at size

theorem support_lower [DecidableEq L] {address : Endpoint L → ℕ} {s : Finset ℕ}
    {e : L × Bool → V × V} {J : Finset L} (inj : Function.Injective address)
    (keep : ∀ f, (∀ p, address p ∈ s → value e p = value f p) → Best f J) :
    4 * J.card ≤ s.card ∧
    (2 * J.card + 3 ≤ Fintype.card V → 2 * Fintype.card L + 2 * J.card ≤ s.card) := by
  have cert : Certifies (covered address s) e J := by
    intro f h
    apply keep
    rintro ⟨i, b⟩ a
    have hb : (i, b) ∈ covered address s := mem_filter.mpr ⟨mem_univ _, a⟩
    cases b
    · exact (h i).1 hb
    · exact (h i).2 hb
  exact ⟨le_trans cert.four (covered_size inj s),
    fun r => le_trans (cert.lower r) (covered_size inj s)⟩

variable {m : ℕ}

def address (p : Endpoint (Fin m)) : ℕ :=
  4 * p.1.1.val + (if p.1.2 then 2 else 0) + (if p.2 then 1 else 0)

theorem address_injective : Function.Injective (address (m := m)) := by
  rintro ⟨⟨i,b⟩,c⟩ ⟨⟨j,d⟩,a⟩
  cases b <;> cases c <;> cases d <;> cases a <;>
    simp [address, Fin.ext_iff] <;> omega

theorem address_lt (i : Endpoint (Fin m)) : address i < 4 * m := by
  rcases i with ⟨⟨j,b⟩,c⟩
  cases b <;> cases c <;> simp [address] <;> omega

theorem address_of_lt {j : ℕ} (h : j < 4 * m) :
    ∃ i : Endpoint (Fin m), address i = j := by
  let a : Fin m := ⟨j / 4, by omega⟩
  refine ⟨((a, decide (j % 4 ≥ 2)), decide (j % 2 = 1)), ?_⟩
  simp only [address, a, decide_eq_true_eq]
  split_ifs <;> omega

end GMP.Execution.Locality.Joining
