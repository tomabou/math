import GMP.Panels.Rules

/-!
# Short sweeps from scalar access and repair rules
-/

namespace GMP.Panels.Short

open GMP.Cost Dispatch Colors Stack

variable {S X : Type} {n : ℕ} {D : Backend S} {H : Tools S} {G : Arena D X n}

def implementation (D : Backend S) (H : Tools S) : Trial S :=
  routine D H (inspector D.service H)

structure Supports (G : Arena D X n) (H : Tools S) : Prop where
  access : ∀ x, G.good x → ∃ L : Guide (G.board x),
    ∃ P : Rules D.service L (G.catalog x) H, (6*P.price+66)*(G.height+1) ≤ (G.catalog x).price
  rate_le : ∀ x, G.good x → rate (G.catalog x) ≤ G.tariff
  root : ∀ x, G.good x → ∀ i j, G.central i j →
    (G.board x).level i = G.height ∧ (G.board x).Reach i j
  persists : ∀ x p y, G.change x p y → ∀ i j, (G.board y).Possible i j →
    (G.board x).Possible i j
  commit : ∀ x u w, G.Present x u w → 0 < G.fuel x → ∀ i j, G.central i j →
    ∀ xs, (G.board x).Route i j xs → Stored w.2 ((i,j)::xs) → G.Advanced x u w i j

theorem Supports.law (h : Supports G H) : Law G H (inspector D.service H) := by
  refine ⟨?_,h.rate_le,h.root,h.persists,h.commit⟩
  intro x hx
  obtain ⟨L,P,bound⟩ := h.access x hx
  exact ⟨L,P.protocol,bound⟩

theorem Supports.runs (h : Supports G H) : G.Runs (implementation D H) := h.law.runs

end GMP.Panels.Short
