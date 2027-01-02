import NR15.Tier.WqVote
import NR53.TieLabGlueInterval
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Renew.Glue

open Finset Matrix Module Skew Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Ordinary Phase Repair.Actual Repair.Actual.Forest
open Refill Restitch Packing
variable {F : Type} [Field F] [DecidableEq F] {n m a b c d k l o j₀ : ℕ}
  {x y : Refill.File F} {κ κ' : Replace.Packet F}
  {R : Fin m → Fin n → Prop} {e : Fin m ↪ Fin n}
  {i j : Fin m} {u v : Fin n} {π : Fin n → ℤ}
  {r : ℕ → Fin m → ℕ} {s : ℕ → Fin n → ℕ}
  {L : Set (Fin n)}

open NR15
def firstPlace (x : Refill.File F) (m : ℕ) (r : ℕ → Fin m → ℕ) (o : ℕ) :=
  ∀ j : Fin m, (x.flags o).1 = j.val → ∀ i : Fin m, Selected x m o i →
    x.price m o i = x.price m o j → x.vectors o i.val ≠ 0 →
    Restitch.extent x m i o ≤ Restitch.extent x m j o ∧ (Restitch.extent x m i o = Restitch.extent x m j o →
      (favored x m i o → favored x m j o) ∧ ((favored x m i o ↔ favored x m j o) → r o i ≤ r o j))

theorem Window.wins (w : Window x y R r s a b l) (u₁ : Vote.Better x m r) (h : k < l) :
    firstPlace y n s (b+k) := by
  have t := w.steps k h
  have z := w.through h.le
  obtain ⟨j,v,m,q,g⟩ := t.pivot
  intro v' p u d f e
  have eq : v' = v := Fin.ext (p.symm.trans g)
  subst v'
  obtain ⟨i,t₀⟩ := t.onto _ d
  obtain ⟨a₀,b₀,c₀⟩ := z.1 t₀
  obtain ⟨a₁,b₁,c₁⟩ := z.1 m
  have v₀ := u₁ _ t.old _ q _ ((t.mask _ _ t₀).mpr d)
    (c₀.trans (f.trans c₁.symm)) (by rwa [t.vector _ _ t₀])
  rw [← a₀,← a₁,← b₀,← b₁]
  refine ⟨v₀.1,fun h => ⟨(v₀.2 h).1,fun d => ?_⟩⟩
  rcases ((v₀.2 h).2 d).eq_or_lt with eq|lt
  · exact (congrArg (s (b+k)) ((w.unique t₀ m).mp (w.source.inj _ t.old.le eq))).le
  exact (z.2 t₀ m lt).le



end NR53.Branched.Rescan.Renew.Glue
