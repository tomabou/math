module

public import Delta.Main

/-! The all-ones specialization, with cardinality in the success event. -/
@[expose] public section

namespace Delta
noncomputable section

variable {E : Type} [Fintype E] [DecidableEq E] {F : Type*} [Field F] [DecidableEq F]
    {ω C c : ℝ}

def Input.Largest (I : Input E F) (o : Reply E) : Prop :=
  match o with
  | none => ¬ ∃ Z, I.Feas Z
  | some Z => I.Feas Z ∧ ∀ Y, I.Feas Y → Y.card ≤ Z.card

omit [Fintype E] [DecidableEq F] in
theorem Input.largest_iff (I : Input E F) (h : ∀ e, I.w e = 1) (o : Reply E) :
    I.Largest o ↔ I.Success o := by
  cases o with
  | none => rfl
  | some Z => simp [Largest,Success,Optimal,score,h]

/-- Corollary for maximum cardinality. The logarithmic argument uses 2N. -/
theorem unweighted_delta_intersection (E : Type) [Fintype E] [DecidableEq E]
    (F : Type*) [Field F] [DecidableEq F]
    (hw : 2 ≤ ω) (hC : 0 ≤ C) (mult : MulProgram F ω C) (hc : 0 < c) :
    let N := Fintype.card E
    ∃ M : Machine E (width N) (repeats N c), ∀ I : Input E F, (∀ e, I.w e = 1) →
      (∀ x Z, (M.run I x).value = some Z → I.Feas Z) ∧
      (1 - ((N:ℝ)+1)^(-c) ≤
        (count (fun x => I.Largest (M.run I x).value) : ℝ) / Fintype.card (Tape E (width N) (repeats N c))) ∧
      ∀ x, ((M.run I x).cost:ℝ) ≤ if N = 0 then 1 else
        2*constant ω C ⌈c⌉₊*(N:ℝ)^ω*(logs (2*N):ℝ)^32 := by
  intro n
  obtain ⟨M,hm⟩ := weighted_delta_intersection E F hw hC mult hc
  refine ⟨M,fun I h => ⟨(hm I).sound,?_,?_⟩⟩
  · simp only [I.largest_iff h]
    exact (hm I).success
  · intro x
    refine (hm I).worst x |>.trans ?_
    have hL : I.size = 2*n := (I.unit_weight h ∅).2.2.2
    change bound ω C ⌈c⌉₊ n I.size ≤ _
    by_cases hn : n = 0
    · simp [bound,hn]
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
    rw [hL,bound,ite_eq_right hn,ite_eq_right hn]
    have e : (n:ℝ)^ω = (n:ℝ)^(ω-1)*n := by rw [← Real.rpow_add_one hn',sub_add_cancel]
    rw [e]
    push_cast
    exact le_of_eq (by ring)

end
end Delta
