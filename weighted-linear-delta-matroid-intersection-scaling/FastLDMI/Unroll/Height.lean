import FastLDMI.Unroll.Path

/-! # Controlling the actual postorder tape by physical heights -/
open Finset LDMI
namespace FastLDMI
namespace Arbor
variable {V K : Type}

/-- Sum of branch lengths on the path followed by axis i. -/
def Twig.altitude (i : V) : Twig V K → ℕ
  | .point => 0
  | .pair _ _ => 0
  | .fork l _ b a => l.toNat + (a (b.m i)).altitude i

def Store.heightAt (x : Store V K) (i : V) := (x.nodes (x.m i)).altitude i

def Store.Cap (x : Store V K) (H : ℕ) := ∀ i, x.heightAt i ≤ H

end Arbor

namespace Unroll
open Arbor
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {k H : ℕ}
  {P : Input V K} {D : Finset V} {s : Fin k → Event V K}
  {x y : Stripe V K} {L M : Matrix V V K} {t : Event V K}

def Stripe.heightAt (x : Stripe V K) (i : V) := (x.nodes (x.m i)).altitude i

theorem Step.add_height (u : Step P D x L t y M) (i : V) :
    y.heightAt i = x.heightAt i + if i ∈ t.scope then t.len.toNat else 0 := by
  cases u with
  | @branch x L h l f b M a o =>
    by_cases j : y.m i = h
    · simp [Stripe.heightAt,opening,emit,covers,j,o.tag,Twig.altitude,o.sub j,add_comm]
    simp [Stripe.heightAt,opening,emit,covers,j,o.valid.fixed]

theorem Step.length (u : Step P D x L t y M) : 1 ≤ t.len.toNat := by
  cases u with
  | branch o => simp only [emit]; have := o.branch.positive; omega

variable (w : Path P D s)

theorem Path.counts (w : Path P D s) (i : V) (m : ℕ) (b : m ≤ k) :
    (univ.filter fun j : Fin k => j.val < m ∧ i ∈ (s j).scope).card ≤ (w.x m).heightAt i := by
  induction m with
  | zero => simp
  | succ m ih =>
    let j : Fin k := ⟨m,b⟩
    let p (t : ℕ) := univ.filter fun r : Fin k => r.val < t ∧ i ∈ (s r).scope
    have a : (p m).card ≤ (w.x m).heightAt i := ih (Nat.le_of_succ_le b)
    rw [(w.step j).add_height]
    by_cases e : i ∈ (s j).scope
    · have u : p (m+1) ⊆ insert j (p m) := by
        simp only [p,subset_iff,mem_filter,mem_univ,true_and,mem_insert]
        intro r h; by_cases t : r = j
        · exact Or.inl t
        exact Or.inr ⟨by have hm : r.val ≠ m := fun e => t (Fin.ext e); omega,h.2⟩
      rw [if_pos e]
      exact (card_le_card u).trans ((card_insert_le ..).trans (Nat.add_le_add a (w.step j).length))
    have u : p (m+1) ⊆ p m := by
      simp only [p,subset_iff,mem_filter,mem_univ,true_and]
      intro r h
      have t : r ≠ j := fun d => e (d ▸ h.2)
      exact ⟨by have hm : r.val ≠ m := fun e => t (Fin.ext e); omega,h.2⟩
    rw [if_neg e,add_zero]
    exact (card_le_card u).trans a

theorem Path.depth {T : Store V K} {H : ℕ} (h : w.x k = stripe T) (b : T.Cap H) (i : V) :
    (univ.filter fun j : Fin k => i ∈ (s j).scope).card ≤ H := by
  have t := w.counts i k le_rfl
  simp only [Fin.isLt,true_and,h] at t
  exact t.trans (b i)

end Unroll
end FastLDMI
