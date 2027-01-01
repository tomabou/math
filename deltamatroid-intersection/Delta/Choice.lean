module

public import Delta.Encoding

/-! The order comparison and its consequences for all partial states. -/
@[expose] public section

namespace Delta
open Mode Function Finset Polynomial
noncomputable section

variable {E K : Type*} [DecidableEq E] [Fintype E] [Field K]

def StepOK (ψ : (E → Mode) → ℕ∞) : Prop :=
  ∀ σ e, σ e = free → min (ψ (update σ e keep)) (ψ (update σ e drop)) ≤ ψ σ

def Extends (σ : E → Mode) (U : Finset E) : Prop :=
  ∀ e, σ e ≠ free → done U e = σ e

theorem StepOK.completion {ψ : (E → Mode) → ℕ∞} (h : StepOK ψ) (σ : E → Mode) :
    ∃ U, Extends σ U ∧ ψ (done U) ≤ ψ σ := by
  suffices ∀ S : Finset E, ∀ τ, (∀ i, τ i = free → i ∈ S) →
      ∃ U, Extends τ U ∧ ψ (done U) ≤ ψ τ from this univ σ (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro τ ht
    let U := univ.filter fun e => τ e = keep
    have hh : done U = τ := by
      funext e
      have hne : τ e ≠ free := fun he => notMem_empty e (ht e he)
      cases h' : τ e <;> simp_all only [U, done, mem_filter, mem_univ, true_and,
        reduceCtorEq, ↓reduceIte, ne_eq, not_true_eq_false]
    exact ⟨U, fun i _ => congrFun hh i, by rw [hh]⟩
  | @insert e S he ih =>
    intro τ ht
    by_cases hf : τ e = free
    · have go (m : Mode) (hm : m ≠ free) (hle : ψ (update τ e m) ≤ ψ τ) :
          ∃ U, Extends τ U ∧ ψ (done U) ≤ ψ τ := by
        obtain ⟨U, hu, hψ⟩ := ih (update τ e m) (by
          intro i hi
          by_cases hi' : i = e
          · subst i; simp [hm] at hi
          · rw [update_of_ne hi'] at hi
            exact (mem_insert.mp (ht i hi)).resolve_left hi')
        refine ⟨U, ?_, hψ.trans hle⟩
        intro i hi
        have hi' : i ≠ e := fun heq => hi (heq ▸ hf)
        simpa [hi'] using hu i (by simpa [hi'])
      rcases min_le_iff.mp (h τ e hf) with hl | hr
      · exact go keep (by decide) hl
      · exact go drop (by decide) hr
    · exact ih τ fun i hi => (mem_insert.mp (ht i hi)).resolve_left (fun hij => hf (hij ▸ hi))

namespace Input
variable (I : Input E K)

def ψ (α : E → K) (σ : E → Mode) := ord (I.D α σ)

theorem formula (α : E → K) (σ : E → Mode) (e : E) :
    let A := I.D (update α e 1) (update σ e keep)
    let B := I.D (update α e 1) (update σ e drop)
    ∃ b, b ^ 2 = 4*A*B ∧ ∀ t,
      I.D (update α e t) (update σ e keep) = A ∧
      I.D (update α e t) (update σ e drop) = B*(C t)^2 ∧
      I.D (update α e t) (update σ e free) = A + b*C t + B*(C t)^2 :=
  I.polar_poly.choice e σ α I.rho

theorem step (α : E → K) : StepOK (I.ψ α) := by
  intro σ e h
  obtain ⟨b, hb, he⟩ := I.formula α σ e
  obtain ⟨ha, hc, hv⟩ := he (α e)
  rw [update_eq_self] at ha hc hv
  rw [← h, update_eq_self] at hv
  unfold ψ
  rw [ha, hc, hv]
  exact disc_step hb _

theorem terminal {σ : E → Mode} {α : E → K} (hn : I.D α σ ≠ 0) :
    ∃ U, Extends σ U ∧ I.Feas (I.decode U) ∧ ↑(2 * I.loss U) ≤ I.ψ α σ := by
  obtain ⟨U, hu, hle⟩ := (I.step α).completion σ
  have hd : I.D α (done U) ≠ 0 :=
    ord_ne_top.mp (ne_top_of_le_ne_top (ord_ne_top.mpr hn) hle)
  exact ⟨U, hu, ((I.end_ne_zero _ _).mp hd).1, (I.end_ord hd).symm.le.trans hle⟩

theorem unavailable (hn : ¬∃ Z, I.Feas Z) (α : E → K) (σ : E → Mode) :
    I.D α σ = 0 := by
  by_contra he
  obtain ⟨U, _, hu, _⟩ := I.terminal he
  exact hn ⟨_, hu⟩

theorem lower {U : Finset E} (h : I.MinLoss U) (α : E → K) (σ : E → Mode) :
    ↑(2 * I.loss U) ≤ I.ψ α σ := by
  by_cases hz : I.D α σ = 0
  · simp [ψ, ord, hz]
  obtain ⟨V, _, hv, hle⟩ := I.terminal hz
  exact (Nat.cast_le.mpr (Nat.mul_le_mul_left 2 (h.2 V hv))).trans hle

theorem optimal_of_le {U V : Finset E} (h : I.MinLoss U)
    (hv : I.Feas (I.decode V)) (hle : I.loss V ≤ I.loss U) : I.MinLoss V :=
  ⟨hv, fun W hw => hle.trans (h.2 W hw)⟩

theorem strict {U : Finset E} {σ : E → Mode} (h : I.MinLoss U)
    (hno : ∀ V, Extends σ V → ¬ I.MinLoss V) (α : E → K) :
    ↑(2 * I.loss U) < I.ψ α σ := by
  by_contra! hle
  have hn := ord_ne_top.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle)
  obtain ⟨V, he, hv, h'⟩ := I.terminal hn
  have hh : 2 * I.loss V ≤ 2 * I.loss U := Nat.cast_le.mp (h'.trans hle)
  exact hno V he (I.optimal_of_le h hv (by omega))

end Input
end
end Delta
