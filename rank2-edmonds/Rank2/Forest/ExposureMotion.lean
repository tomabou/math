import Rank2.Forest.ExposureMechanism

/-! Concatenating exact costs telescopes the number of dense
refreshes. The order of the six positions is arbitrary and fixed
before any field values are supplied. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose.Device
open Internal Internal.Cut Play
open Pencil Transfer
open scoped Classical

variable {m d k i j n w h c b' U : ℕ} {K : Type} [Field K] [DecidableEq K]
  {a : Left m K} {C R : Mid m K} {b : Right m K} {x y r t : Fin m}
  {g : Gauge K} {z : Fin d → K} {u : Fin m → K} {D : Book m k K}
  {G : Roads m} {S : Schedule m} {σ : Fin 6 → Fin m} {M : Surface m K}
open Polynomial
variable {J : Finset (Fin 6)} {l : Fin 6} {s : K} {P : ℕ[X]}

namespace Gear
variable (f : Gear d m k)

theorem step_ok (hs : S.card ≤ 16*m) (e : State g h j z a C b i u D)
    (hm : Advance G S σ M D.flat (insert l J)) (hl : l ∉ J) (hi : i < 12*m) :
    ∃ u' D', Cost g (f.step G S hs σ J l i) (entry z u D) (entry z u' D')
      (stepW m k f.w + f.fresh i) (f.heat j) ∧ State g h j z a C b (i+1) u' D' ∧
      Advance G S σ M D'.flat J := by
  obtain ⟨u',D',hc,he,ha,hh⟩ := f.shift_ok hs e hm hl hi
  by_cases hn : k ∣ i+1
  · simp only [step,fresh,hn,ite_true]
    have hb := hc.seq (reset_ok he.data f.fast f.ambient f.batch)
    refine ⟨_,_,hb.weaken le_rfl (max_le le_rfl (le_max_right _ _)),he.blank,?_⟩
    rwa [Book.blank_flat]
  simp only [step,fresh,hn,ite_false,add_zero]
  exact ⟨_,_,hc,⟨he,hh hn⟩,ha⟩

abbrev RunWindow (d m k : ℕ) := Code (Desk d m k) (Desk d m k)

def Paid (G : Roads m) (S : Schedule m) (σ : Fin 6 → Fin m)
    (i : ℕ) (J : Finset (Fin 6)) (p : RunWindow d m k) :=
  ∀ {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {h j : ℕ}
    {z : Fin d → K} {a : Left m K} {C : Mid m K} {b : Right m K}
    {u : Fin m → K} {D : Book m k K} {M : Surface m K},
    State g h j z a C b i u D → Advance G S σ M D.flat J →
    ∃ u' D', Cost g p (entry z u D) (entry z u' D')
      (f.elapsed (i+J.card) - f.elapsed i) (f.heat j) ∧
      State g h j z a C b (i+J.card) u' D' ∧ Advance G S σ M D'.flat ∅

theorem motion (G : Roads m) (hs : S.card ≤ 16*m) (σ : Fin 6 → Fin m)
    (i : ℕ) (J : Finset (Fin 6)) (hi : i+J.card ≤ 12*m) :
    ∃ p, f.Paid G S σ i J p := by
  induction J using Finset.induction_on generalizing i with
  | empty =>
    refine ⟨.arg,?_⟩
    intro K _ _ g h j z a C b u D M e h₀
    simp only [Finset.card_empty,Nat.add_zero,Nat.sub_self]
    refine ⟨_,_,(Cost.arg e.data.all).weaken le_rfl ?_,e,h₀⟩
    have hh := Book.appendH_ge k (Book.factorH j)
    exact hh.trans (le_max_of_le_left (le_max_of_le_right (le_max_right _ _)))
  | @insert l J hl ih =>
    rw [Finset.card_insert_of_notMem hl] at hi
    obtain ⟨p,hp⟩ := ih (i+1) (by omega)
    refine ⟨(f.step G S hs σ J l i).seq p,?_⟩
    intro K _ _ g h j z a C b u D M e h₀
    obtain ⟨u',D',hc,he,ha⟩ := f.step_ok hs e h₀ hl (by omega)
    obtain ⟨u'',D'',hc',he',ha'⟩ := hp he ha
    rw [Finset.card_insert_of_notMem hl,show i+(J.card+1) = i+1+J.card by omega]
    refine ⟨_,_,(hc.seq hc').weaken ?_ (max_le le_rfl le_rfl),he',ha'⟩
    have hh := f.elapsed_succ i
    have h₁ := f.elapsed_mono (Nat.le_add_right (i+1) J.card)
    omega

theorem six (G : Roads m) (hs : S.card ≤ 16*m) (σ : Fin 6 → Fin m) (hi : i < 2*m) :
    ∃ p : RunWindow d m k, ∀ {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {h j : ℕ}
      {z : Fin d → K} {a : Left m K} {C : Mid m K} {b : Right m K}
      {u : Fin m → K} {D : Book m k K},
      State g h j z a C b (6*i) u D → Safe G D.flat → Tiny (window D.flat σ) →
      ∃ u' D', Cost g p (entry z u D) (entry z u' D')
        (f.elapsed (6*(i+1)) - f.elapsed (6*i)) (f.heat j) ∧
        State g h j z a C b (6*(i+1)) u' D' ∧ Advance G S σ D.flat D'.flat ∅ := by
  have ht : 6*i+(Finset.univ : Finset (Fin 6)).card = 6*(i+1) := by
    rw [Finset.card_univ,Fintype.card_fin]; omega
  obtain ⟨p,hp⟩ := f.motion G hs σ (6*i) Finset.univ (by omega)
  refine ⟨p,?_⟩
  intro K _ _ g h j z a C b u D e h₀ hh
  rw [←ht]
  exact hp e (Advance.start h₀ hh S)

end Gear
end Rank2.Expose.Device

