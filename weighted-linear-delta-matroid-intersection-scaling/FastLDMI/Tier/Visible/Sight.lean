import FastLDMI.Tier.Visible.Reset

/-! # Only principal columns and already issued probes are visible -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Visible
open Pass Arbor Traverse Stream Focus Polar Polar.Frontier Pulse MM MM.Schur Material
open Emit (ordinal ordinal_len)
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {a b p q m n k H : ℕ} {x y : Traverse.State V K} {t : Policy}
  {r : Axis V} {s s' : Traverse.Entry V K} {e : V ≃ Fin m}
  {es : List (Traverse.Entry V K)} {F : Jobs V K k}
  {α β : Fin k} {i j h : Fin m} {u w : Fin n}
  {A B : Sq K (m+n)} {G L : Square K m k}
  {D : Finset (Fin m)} {Z : Finset V}


def probe (m : ℕ) (i : Fin k) := Fin.natAdd m (right i)
def port (k : ℕ) (e : V ≃ Fin m) (i : V) := Fin.castAdd (k+k) (e i)

def edge (t : Policy) (e : V ≃ Fin m) (D : Finset (Fin m)) (F : Jobs V K k)
    (n : ℕ) (i j : Fin (GridSize m k)) :=
  ∃ α : Fin k, j = probe m α ∧ (n ≤ α.val ∨ ¬idle t e D F α) ∧
    ∃ v ∈ (F α).item.scope, i = port k e v

def sight (t : Policy) (e : V ≃ Fin m) (D : Finset (Fin m)) (F : Jobs V K k)
    (n : ℕ) (i j : Fin (GridSize m k)) :=
  Trial.top F D i ∨ Trial.top F D j ∨
    edge t e D F n i j ∨ edge t e D F n j i

omit [DecidableEq V] [Fintype V] [Field K] in
theorem port_ne_probe (e : V ≃ Fin m) (v : V) (α : Fin k) : port k e v ≠ probe m α := by
  intro a
  have b := congrArg Fin.val a
  simp only [port,probe,Fin.val_castAdd,Fin.val_natAdd] at b
  omega

omit [DecidableEq V] [Fintype V] [Field K] in
theorem top_port (e : V ≃ Fin m) (v : V) :
    Trial.top F D (port k e v) ↔ e v ∈ D := by
  change Trial.top F D (finSumFinEquiv (inl (e v))) ↔ _
  simp [Trial.top,Trial.marks]

omit [Fintype V] [Field K] in
theorem symmetric (t : Policy) (e : V ≃ Fin m) (D : Finset (Fin m)) (F : Jobs V K k) (n : ℕ) :
    Symmetric (sight t e D F n) := by
  intro i j p; unfold sight at p ⊢; tauto

omit [Fintype V] [Field K] in
theorem edge_prev {i j : Fin (GridSize m k)} (w : edge t e D F α.val i j) :
    edge t e D F (α.val+1) i j ∨ idle t e D F α ∧ j = probe m α := by
  obtain ⟨β,rfl,z,h⟩ := w
  by_cases g : α = β ∧ idle t e D F α
  · right; rw [← g.1]; exact ⟨g.2,rfl⟩
  left
  refine ⟨β,rfl,?_,h⟩
  rcases z with a|a
  · by_cases x : α = β
    · subst β; exact .inr (fun d => g ⟨rfl,d⟩)
    exact .inl (by omega)
  exact .inr a

omit [Fintype V] [Field K] in
theorem prev {i j : Fin (GridSize m k)} (w : sight t e D F α.val i j) :
    sight t e D F (α.val+1) i j ∨ idle t e D F α ∧ (i = probe m α ∨ j = probe m α) := by
  rcases w with h|h|h|h
  · exact .inl (.inl h)
  · exact .inl (.inr (.inl h))
  · rcases edge_prev h with v|⟨a,b⟩
    · exact .inl (.inr (.inr (.inl v)))
    exact .inr ⟨a,.inr b⟩
  rcases edge_prev h with v|⟨a,b⟩
  · exact .inl (.inr (.inr (.inr v)))
  exact .inr ⟨a,.inl b⟩

end
end FastLDMI.Tier.Visible
