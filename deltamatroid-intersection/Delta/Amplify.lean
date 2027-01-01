module

public import Delta.Compile

/-! Counting over the fair bit tape. No independence of different roots,
nor any probability estimate for an intermediate comparison, is needed. -/
@[expose] public section

namespace Delta
open Finset
noncomputable section

variable {F K : Type*} [Field F] [Field K] {E : Type} [Fintype E] [DecidableEq E]
    {l Q t u : ℕ} {r : Rate}

theorem favorable_half (I : Input E F) (h : ∃ Z, I.Feas Z)
    (a : Alphabet F K l Q) (j : Fin l) (hp : 0 < Q) (hq : 2*Fintype.card E ≤ Q) :
    2 * count (fun x => ¬ Favorable I a j x) ≤ Fintype.card (E → Fin Q) := by
  let H := I.map a.chart.f
  have hh : ∃ Z, H.Feas Z := by simpa [H] using h
  obtain ⟨U,hu,hm⟩ := H.minimal_exists hh
  have z := H.root_count hu hm (a.value j) (a.inj j) (by simpa using hp)
  rw [Fintype.card_fin] at z
  let d := Fintype.card E - U.card
  have he : Fintype.card (E → Fin Q) = Q^(U.card+d) := by
    rw [Fintype.card_fun,Fintype.card_fin,Nat.add_sub_of_le (card_le_univ U)]
  have hc := count_failure hp he z
  have hs : Q * count (fun x => ¬ Favorable I a j x) ≤ d * Fintype.card (E → Fin Q) :=
    (Nat.mul_le_mul_left Q (count_mono (fun _ bad good => bad ⟨U,hu,good⟩))).trans hc
  have hd : 2*d ≤ Q := by unfold d; omega
  apply Nat.le_of_mul_le_mul_left _ hp
  linarith only [hs,Nat.mul_le_mul_right (Fintype.card (E → Fin Q)) hd]

theorem independent_trials {X : Type*} [Fintype X] (bad : X → Prop)
    (h : 2 * count bad ≤ Fintype.card X) (u : ℕ) :
    2^u * count (fun x : Fin u → X => ∀ i, bad (x i)) ≤ Fintype.card (Fin u → X) := by
  have hp : count (fun x : Fin u → X => ∀ i, bad (x i)) = (count bad)^Fintype.card (Fin u) := by
    convert! count_pi bad (Fin u) using 1
    congr 1
    exact Subsingleton.elim _ _
  rw [hp,Fintype.card_fun,Fintype.card_fin,← mul_pow]
  exact Nat.pow_le_pow_left h _

variable [DecidableEq F]

def fails (M : Machine E t u) (I : Input E F) (x : Tape E t u) :=
  ¬ I.Success (M.run I x).value

omit [Fintype E] [DecidableEq F] in
theorem impossible {I : Input E F} (h : ¬ ∃ Z, I.Feas Z) {o} (hs : I.Sound o) :
    o = none ∧ I.Success o := by
  cases o with
  | none => exact ⟨rfl,h⟩
  | some Z => exact (h ⟨Z,hs _ rfl⟩).elim

theorem Verified.error {M : Machine E t u} {I : Input E F} (h : Verified M I r)
    (hq : 2*Fintype.card E ≤ 2^t) :
    2^u * count (fails M I) ≤ Fintype.card (Tape E t u) := by
  obtain ⟨l,a,j,all⟩ := h
  by_cases he : ∃ Z, I.Feas Z
  · let p := fun x => ¬Favorable I a j x
    let f := fun x : Assign E (2^t) u => ∀ i, p (x i)
    have h₁ : count (fails M I) ≤ count f := by
      rw [← count_congr (p := fun x => f (decodeBits E t u x)) (decodeBits E t u) (fun _ => Iff.rfl)]
      exact count_mono fun x hbad i hg => hbad ((all x).1.2 ⟨i,hg⟩)
    rw [Fintype.card_congr (decodeBits E t u)]
    exact (Nat.mul_le_mul_left _ h₁).trans
      (independent_trials p (favorable_half I he a j (Nat.pow_pos (by decide)) hq) u)
  · have empty : count (fails M I) = 0 := by
      have hf : fails M I = fun _ => False :=
        funext fun x => propext (iff_false_intro fun bad => bad (impossible he (all x).1.1).2)
      simp [hf,count]
    simp [empty]

def Exact (M : Machine E t u) (I : Input E F) (cost : ℕ) :=
  (∀ x, I.Sound (M.run I x).value ∧ (M.run I x).cost ≤ cost) ∧
    2^u * count (fails M I) ≤ Fintype.card (Tape E t u)

theorem exact_nonempty (m : Square F r) (hn : 0 < Fintype.card E)
    (hl : 40*Fintype.card E ≤ r.limit) (ht : 0 < t) (hq : 2*Fintype.card E ≤ 2^t) (u : ℕ) :
    ∃ M : Machine E t u, ∀ I : Input E F, Exact M I (charge r t u (Fintype.card E) I.size) := by
  obtain ⟨M,h⟩ := compile m hn hl ht u
  refine ⟨M,fun I => ⟨?_,(h I).error hq⟩⟩
  obtain ⟨_,_,_,v⟩ := h I
  exact fun x => ⟨(v x).1.1,(v x).2⟩

theorem exact_empty (E : Type) [Fintype E] [DecidableEq E] (h : Fintype.card E = 0)
    (F : Type*) [Field F] [DecidableEq F] (t u : ℕ) :
    ∃ M : Machine E t u, ∀ I : Input E F, Exact M I 1 := by
  have _ := Fintype.card_eq_zero_iff.mp h
  let M : Machine E t u := ⟨0,.done (.stop []),.done (.stop [])⟩
  refine ⟨M,fun I => ?_⟩
  have ok : I.Optimal ∅ := by
    refine ⟨⟨by simp [Matrix.det_isEmpty],by simp [Matrix.det_isEmpty]⟩,?_⟩
    intro Y _
    rw [eq_empty_of_isEmpty Y]
  have hs (x) : I.Success (M.run I x).value := by rw [M.empty _ _ h]; exact ok
  constructor
  · intro x
    rw [M.empty I x h]
    refine ⟨?_,le_rfl⟩
    rintro Z e
    cases e
    exact ok.1
  · have hf : fails M I = fun _ => False :=
      funext fun x => propext (iff_false_intro fun bad => bad (hs x))
    simp [hf,count]

end
end Delta
