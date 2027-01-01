module

public import Delta.Main
public import Delta.LeafIdentity

/-! The fixed-label result D at the level of executable decision programs.
This is an interface to the same recovery core used by the main theorem. -/
@[expose] public section

namespace Delta
noncomputable section
open Accounting
variable {E : Type} [Fintype E] [DecidableEq E] {F : Type*} [Field F] [DecidableEq F]
    {r : Rate} {ω C : ℝ}

abbrev TrialCode (E : Type) := Code (Cells E ⊕ E) (Reply E)
abbrev TrialProgram (E : Type) := Gate E Empty (TrialCode E)

def runTrial (p : TrialProgram E) (I : Input E F) (α : E → F) : Timed (Reply E) :=
  (p.run I.board Empty.elim).bind fun c =>
    (c.run (Sum.elim I.data α)).bind emit

private theorem fixedCode (q : Board E) (m : Square F r) (hl : 40*Fintype.card E ≤ r.limit) :
    ∃ p : TrialCode E, ∀ (I : Input E F), I.board = q → ∀ α,
      let v := p.run (Sum.elim I.data α)
      I.TrialOK α v.value ∧ v.cost ≤ 5*trialBound r (32*q.size) (Fintype.card E) := by
  by_cases he : Fintype.card E = 0
  · have _ := Fintype.card_eq_zero_iff.mp he
    refine ⟨.stop (some ∅),fun I _ α => ⟨?_,Nat.zero_le _⟩⟩
    change I.TrialOK α (some ∅)
    refine ⟨by simp [Input.D,Matrix.det_isEmpty],?_⟩
    rintro Z e
    cases e
    exact ⟨⟨by simp [Matrix.det_isEmpty],by simp [Matrix.det_isEmpty]⟩,by simp [Input.loss]⟩
  let W := {I : Input E F // I.board = q} × (E → F)
  let input := fun w : W => Sum.elim w.1.val.data w.2
  let Γ := Plan.initial input
  have g : Loaded Γ (fun w => w.1.val) (fun w => w.2) q :=
    ⟨fun w _ => w.1.property, fun i j => Γ.read ⟨.inl (true,i,j),rfl⟩,
      fun i j => Γ.read ⟨.inl (false,i,j),rfl⟩,fun i => Γ.read ⟨.inr i,rfl⟩⟩
  have z := (fixed_trial g (Nat.pos_of_ne_zero he) hl le_rfl).lower m
    (fun _ _ d ⟨o,h⟩ => ⟨o,fun w hw => h w (d.1 w hw)⟩)
  obtain ⟨p,hp⟩ := z.extract (fun w o => w.1.val.TrialOK w.2 o) (fun _ => id)
  exact ⟨p,fun I eq α => hp (⟨I,eq⟩,α)⟩

/-- D. At every public cap B the same program accepts all labels, twists,
weights and matrix cells. The bound depends only on the actual instance. -/
theorem fixed_label_program (E : Type) [Fintype E] [DecidableEq E]
    (F : Type*) [Field F] [DecidableEq F] (B : ℕ)
    (hw : 2 ≤ ω) (hC : 0 ≤ C) (m : MulProgram F ω C) :
    let N := Fintype.card E
    ∃ p : TrialProgram E, ∀ I : Input E F, I.size ≤ B → ∀ α : E → F,
      let y := runTrial p I α
      ((y.value = none ↔ I.attachedDet α star = 0) ∧ ∀ Z, y.value = some Z →
        I.Feas Z ∧ ↑(2 * I.loss (I.decode Z)) ≤ ord (I.attachedDet α star)) ∧
      ((¬ ∃ Z, I.Feas Z) → y.value = none) ∧
      (∀ U, I.MinLoss U → ord (I.attachedDet α star) = ↑(2*I.loss U) → I.Success y.value) ∧
      y.cost ≤ 8*I.size + (5*trialBound (tariff ω C N) (32*I.size) N + (2*N+3)) := by
  intro n
  have sq := (m.certified hC).available hw hC n
  choose c hc using (fun q : Board E => fixedCode q sq (le_refl (40*n)))
  obtain ⟨p,hp⟩ := Gate.load (J := Empty) B (fun b _ => c b)
  refine ⟨p,fun I hb α => ?_⟩
  obtain ⟨hv,ht⟩ := hp I.board Empty.elim hb
  simp only [Fintype.card_eq_zero,mul_zero,add_zero] at ht
  obtain ⟨h,hc⟩ := hc I.board I rfl α
  have e := emit_spec ((c I.board).run (Sum.elim I.data α)).value
  simp only [runTrial,Timed.bind,hv,e.1,Input.attachedDet_eq]
  exact ⟨h,fun bad => h.1.mpr (I.unavailable bad α star),fun _ => h.success,
    Nat.add_le_add ht (Nat.add_le_add hc e.2)⟩

omit [DecidableEq F] in
/-- P. The finite count for the attached-leaf determinant is independent
of the implementation of the recovery tree. -/
theorem Input.good_label_count {Ω : Type*} [Fintype Ω] (I : Input E F) {U : Finset E}
    (hu : I.MinLoss U) (hm : ∀ V, V ⊂ U → ¬ I.MinLoss V)
    (f : Ω → F) (hf : Function.Injective f) (hQ : 0 < Fintype.card Ω) :
    Fintype.card Ω ^ U.card * (Fintype.card Ω - 1)^(Fintype.card E - U.card) ≤
    count (fun x : E → Ω => ord (I.attachedDet (f ∘ x) star) = ↑(2 * I.loss U)) := by
  simp only [Input.attachedDet_eq]
  exact I.root_count hu hm f hf hQ

end
end Delta
