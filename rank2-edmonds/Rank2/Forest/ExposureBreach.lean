import Rank2.Forest.ExposureBasin

/-! Terminal branch of the second phase. A local witness
test at every marked nonneighbor certifies the whole set. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose.Play
open Internal Internal.Cut
open Rank2.Prime (Edge H)
open scoped Classical

variable {m i j n b c f : ℕ} {K : Type} [Field K]
    {x y u v r t k l w : Fin m} {W Z : Cells m K}
    {X Y : Set (Fin m)}

variable {G : Roads m} {q : Game m} {P Q : Claim m}


def sites (A : Finset (Fin m)) (σ : Fin m → Fin 6 → Fin m) : Claim m :=
  fun _ _ W => ∀ i ∈ A, Good (part W (σ i))

theorem Rules.each (h : Rules G q) (A : Finset (Fin m)) (σ : Fin m → Fin 6 → Fin m)
    (hk : q i b (add P (sites A σ))) :
    q i (A.card+b) P := by
  induction A using Finset.induction_on generalizing P with
  | empty =>
    rw [Finset.card_empty,zero_add]
    exact h.infer (fun hp => ⟨hp,by simp [sites]⟩) hk
  | @insert j A hj ih =>
    rw [Finset.card_insert_of_notMem hj,add_right_comm,add_comm _ 1]
    apply h.check (σ j)
    apply ih
    refine h.infer ?_ hk
    intro K _ W hh
    refine ⟨hh.1.1,?_⟩
    intro k he
    rcases Finset.mem_insert.mp he with e|e
    · subst k; exact hh.1.2
    exact hh.2 k e

def gain (x r u t : Fin m) : Claim m :=
  fun _ _ W => Attached W x r u t ∧ ¬ FitsCells W x r u t

theorem Rules.breach (h : Rules G q) (B : Basin x y r) (hu : u ∈ B.X) (ht : t ∉ B.X)
    (hb : LeadsTo P B.top) (hg : LeadsTo P (gain x r u t)) (he : LeadsTo P (edge y t)) :
    q i (m+(1+b)) P := by
  have hc : (Finset.univ : Finset (Fin m)).card = m := by simp
  apply h.pay (b := (Finset.univ : Finset (Fin m)).card + (1+b)) (by rw [hc])
  apply h.each _ (fun v => Trio y v t)
  apply h.check (StepOne x u r t y)
  apply h.finish x y r
  intro K _ W hh
  have h₀ := hb hh.1.1
  have hf := h₀.pivot
  have h₁ := he hh.1.1
  have h₂ := hg hh.1.1
  refine .inr ⟨hf.left,hf.right,hf.large,hf.small,B.X,h₀.live.spread,
    B.first,B.avoids,B.outside,?_,u,hu,t,ht,h₁,at_violation hh.2 hf
    (h₀.large _ hu) h₂.2 h₁ h₂.1⟩
  intro v hv
  exact Good.absent (hh.1.2 v (Finset.mem_univ _)) (x := 0) (u := 1) (h₀.large _ hv)

end Rank2.Expose.Play

