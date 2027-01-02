import NR15.Tier.KdMatrix
import NR15.Tier.KeVerdict
import NR53.WideLabUpperInside
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir
open Contacts Finset
open NR53.Branched Rescan.Period Rescan.Period.Partition Phys Wedge Wedge.Recover
open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested
open Matrix Skew
open scoped Classical
variable {n : ℕ} {F : Type} [Field F] [DecidableEq F]
  {α : Structure (Fin n)} {c : Upper (Fin n)}
  {π f σ : Fin n → ℤ} {root pin ρ : Fin n → Fin n}
  {s : Fin n → Bool} {r : Bool}
  {P : FamilyOut F (Fin n)}
  {A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)}
  {A : Form F (Fin n → F)} {i j : Fin n}


def Template (L : Set (Fin n)) (root : Fin n → Fin n) (s : Fin n → Bool) :=
  ∀ j ∈ L, root j = j →
    (∃ i, root i = j ∧ i ≠ j) ∧ Phys.binary s {i | root i = j}

theorem real_part (e : Built r α π f σ P A₀) (b : α.Pairs (Refill.localName root)) :
    Template α.zone root s := by
  induction e with
  | void => exact fun _ h => h.elim
  | @pair i j _ _ _ ne _ _ =>
    intro k h q
    obtain ⟨p,r,z⟩ := b
    have w : k = j := by
      rcases (show k = j ∨ k = i from h) with l|l
      · exact l
      rw [← q,l,r]
    subst k
    exact ⟨⟨i,r,ne⟩,fun _ => ⟨j,i,z⟩⟩
  | merge _ _ _ a g =>
    rintro j (h|h) p
    · exact a b.1 _ h p
    exact g b.2 _ h p
  | raise _ _ _ _ _ _ _ _ _ t => exact t b
  | adjust _ _ _ t => exact t b

theorem upper_part (b : Refill.Labels root ρ c)
    :
    (∀ i ∈ c.zone, ∀ j, root i = root j → j ∈ c.zone) ∧
    (∀ r₀ : Fin n → Fin n, (∀ i ∈ c.zone, r₀ i = root i) →
      (∀ i ∈ c.zone, ∀ j, r₀ i = r₀ j → j ∈ c.zone) →
      Refill.Labels r₀ ρ c) := by
  have pair (α : Structure (Fin n)) (e : α.Pairs (Refill.localName root)) :
      (∀ i ∈ α.zone, ∀ j, root i = root j → j ∈ α.zone) ∧
      (∀ r₀ : Fin n → Fin n, (∀ i ∈ α.zone, r₀ i = root i) →
        (∀ i ∈ α.zone, ∀ j, r₀ i = r₀ j → j ∈ α.zone) →
        α.Pairs (Refill.localName r₀)) := by
    induction α with
    | void => exact ⟨fun _ h => h.elim,fun _ _ _ => trivial⟩
    | pair j i =>
      obtain ⟨a,b,z⟩ := e
      have l : j ∈ (Structure.pair j i).zone := Or.inl rfl
      have g : i ∈ (Structure.pair j i).zone := Or.inr rfl
      refine ⟨?_,?_⟩
      · rintro x (h|h) y q
        · subst x; exact z _ (q.symm.trans a)
        subst x; exact z _ (q.symm.trans b)
      intro t d c
      refine ⟨(d j l).trans a,(d i g).trans b,fun k y => ?_⟩
      exact z k ((d k (c j l _ (((d j l).trans a).trans y.symm))).symm.trans y)
    | merge a b h k =>
      obtain ⟨x,y⟩ := h e.1
      obtain ⟨u,w⟩ := k e.2
      constructor
      · rintro i (a|a) j d
        · exact Or.inl (x _ a _ d)
        exact Or.inr (u _ a _ d)
      intro p t f
      refine ⟨y p (fun i z => t i (.inl z)) ?_,w p (fun i z => t i (.inr z)) ?_⟩
      · intro i m j e
        exact x _ m _ ((t i (.inl m)).symm.trans (e.trans (t _ (f _ (.inl m) _ e))))
      intro i m j e
      exact u _ m _ ((t i (.inr m)).symm.trans (e.trans (t _ (f _ (.inr m) _ e))))
    | stretchBy _ _ h => exact h e

  induction c with
  | real α => exact pair α b
  | cut =>
    refine ⟨fun i h j y => ((b i h).2 j).mpr y.symm,?_⟩
    intro g d e i l
    exact ⟨(d i l).trans (b i l).1,fun j => ⟨fun t => ((d j t).trans
      (((b i l).2 j).mp t)).trans (d i l).symm,fun t => e _ l _ t.symm⟩⟩
  | merge _ _ h k =>
    obtain ⟨x,y⟩ := h b.1
    obtain ⟨u,w⟩ := k b.2
    constructor
    · rintro i (a|a) j d
      · exact Or.inl (x _ a _ d)
      exact Or.inr (u _ a _ d)
    intro p t f
    refine ⟨y p (fun i z => t i (.inl z)) ?_,w p (fun i z => t i (.inr z)) ?_⟩
    · intro i m j e
      exact x _ m _ ((t i (.inl m)).symm.trans (e.trans (t _ (f _ (.inl m) _ e))))
    intro i m j e
    exact u _ m _ ((t i (.inr m)).symm.trans (e.trans (t _ (f _ (.inr m) _ e))))
  | rise _ _ h => exact h b

theorem upper_template (a : Upper.Build r c ρ π f σ P A₀) (b : Refill.Labels root ρ c)
    (l : c.FitsLeaves π σ) (v : ∀ i ∈ c.zone, σ i = signs s i) : Template c.zone root s := by
  induction a with
  | real g => exact real_part g b
  | cut =>
    intro j q d
    obtain ⟨k,y,o⟩ := l.2.2 _ q
    obtain ⟨i,e,w⟩ := l.1
    refine ⟨⟨k,(((b j q).2 k).mp y).trans d,o⟩,?_⟩
    intro t
    have g := t i ((((b j q).2 i).mp e).trans d)
    exact (w ((v _ e).trans (by simp [signs,g]))).elim
  | merge _ _ _ h k =>
    rintro i (j|j) m
    · exact h b.1 l.1 (fun a e => v a (.inl e)) _ j m
    exact k b.2 l.2 (fun a e => v a (.inr e)) _ j m
  | raise _ _ _ _ _ _ _ _ _ h => exact h b l v
  | adjust _ _ g h =>
    exact h (b.congr (fun i e => (g i e).2.2.2.symm))
      (l.congr (fun i e => ⟨(g i e).1.symm,(g i e).2.2.1.symm⟩))
      (fun i e => (g i e).2.2.1.trans (v i e))

end NR53.Recovery.Mid.Fir
