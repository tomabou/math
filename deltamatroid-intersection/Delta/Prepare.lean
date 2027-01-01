module

public import Delta.Labels

/-! Choice of field representation, bounded search and label supply.
The bound Q = 2^t permits exactly t fair bits per element. -/
@[expose] public section

namespace Delta
namespace Seed
open View SplitField
noncomputable section

variable {W F : Type*} [Field F] {Q t l p : ℕ} {Γ : View W F}

def prep (Q t : ℕ) := Q*Q+Q + (Q*Q*(t*(50*box t*(2*t+1))) + Q*labelCost t)

def firstZero (Q : ℕ) (u : Fin Q → F) (j : ℕ) :=
  (j = 0 ∧ ∀ i : Fin Q, 0 < i.val → u i ≠ 0) ∨
  (∃ i : Fin Q, 0 < i.val ∧ i.val = j ∧ u i = 0 ∧
    ∀ k : Fin Q, 0 < k.val → u k = 0 → j ≤ k.val)

theorem discover {x : W → Fin Q → F} (hx : ∀ i, Γ.Has fun w => x w i) :
    Plan raw Γ Q fun Δ => ∃ j, ∀ w, Δ.live w → firstZero Q (x w) j := by
  have h := Plan.inspect (r := raw) (f := fun i w => x w i) hx
  rw [Fintype.card_fin] at h
  refine h.post ?_
  intro Δ _ tests
  classical
  let z := Finset.univ.filter fun i : Fin Q => 0 < i.val ∧ ∀ w, Δ.live w → x w i = 0
  have hit (w) (hw : Δ.live w) (i : Fin Q) :
      i ∈ z ↔ 0 < i.val ∧ x w i = 0 := by
    simp only [z,Finset.mem_filter,Finset.mem_univ,true_and]
    exact and_congr_right fun _ => ⟨fun g => g w hw,
      fun h => (tests i).resolve_right fun g => g w hw h⟩
  by_cases hz : z.Nonempty
  · obtain ⟨i,hi,minimal⟩ := Finset.exists_min_image z Fin.val hz
    refine ⟨i.val,fun w hw => .inr ⟨i,((hit w hw i).mp hi).1,rfl,((hit w hw i).mp hi).2,?_⟩⟩
    exact fun k hk eq => minimal k ((hit w hw k).mpr ⟨hk,eq⟩)
  · exact ⟨0,fun w hw => .inl ⟨rfl,fun i hi he => hz ⟨i,(hit w hw i).mpr ⟨hi,he⟩⟩⟩⟩

theorem firstZero_eq {j : ℕ} (h : firstZero Q (fun i => (i.val : F)) j) :
    j = if ringChar F < Q then ringChar F else 0 := by
  have lo (i : ℕ) (hi : 0 < i) (he : (i : F) = 0) : 0 < ringChar F ∧ ringChar F ≤ i := by
    have d := (ringChar.spec F i).mp he
    exact ⟨Nat.pos_of_dvd_of_pos d hi,Nat.le_of_dvd hi d⟩
  rcases h with ⟨rfl,no⟩|⟨i,hi,rfl,e,low⟩
  · split
    next hp =>
      by_contra! hn
      exact no ⟨ringChar F,hp⟩ (Nat.pos_of_ne_zero (Ne.symm hn))
        (CharP.cast_eq_zero F (ringChar F))
    next => rfl
  · have h₁ := lo i.val hi e
    have hp := h₁.2.trans_lt i.isLt
    rw [ite_eq_left hp]
    exact Nat.le_antisymm (low ⟨_,hp⟩ h₁.1 (CharP.cast_eq_zero F _)) h₁.2

theorem gather (Γ : View W F) (Q : ℕ) :
    Plan raw Γ (Q*Q+Q) fun Δ => Numbers Δ Q ∧ ∃ j, ∀ w, Δ.live w →
      j = if ringChar F < Q then ringChar F else 0 := by
  refine (numbers Γ Q).bind ?_
  intro Δ _ h
  refine (discover (x := fun _ i => (i.val : F)) h).post ?_
  rintro Θ d ⟨j,z⟩
  exact ⟨h.mono d,j,fun w hw => firstZero_eq (z w hw)⟩

theorem pad_size (e : Q = 2^t) (hp : 1 < p) (hs : p < Q) :
    let l := Nat.clog p Q
    0 < l ∧ l ≤ t ∧ Q ≤ p^l ∧ p^l ≤ Q*Q := by
  intro l
  have hQ : 1 < Q := by omega
  have hl : 0 < l := Nat.clog_pos hp hQ
  refine ⟨hl,Nat.clog_le_of_le_pow (e.le.trans (Nat.pow_le_pow_left hp t)),Nat.le_pow_clog hp _,?_⟩
  have hh := Nat.pow_pred_clog_lt_self p hQ
  calc
    _ = p^l.pred*p := by rw [← pow_succ,show l.pred+1 = l from Nat.succ_pred_eq_of_pos hl]
    _ ≤ _ := Nat.mul_le_mul hh.le hs.le

theorem label_mono (h : l ≤ t) : labelCost l ≤ labelCost t := by
  unfold labelCost box
  gcongr

theorem prepare (F W : Type*) [Field F] (ht : 0 < t) (e : Q = 2^t) :
    ∃ l, 0 < l ∧ l ≤ t ∧ ∃ a : Alphabet F (AlgebraicClosure F) l Q,
      ∀ Γ : View W F, Plan raw Γ (prep Q t) a.Ready := by
  let f := algebraMap F (AlgebraicClosure F)
  by_cases h : ringChar F = 0 ∨ Q ≤ ringChar F
  · obtain ⟨a,g⟩ := large (W := W) f h
    refine ⟨1,by decide,ht,a,fun Γ => ?_⟩
    exact ((gather Γ Q).post fun Δ _ x => g Δ x.1).weaken (Nat.le_add_right _ _)
  push Not at h
  let p := ringChar F
  have hp : p.Prime := (CharP.char_is_prime_or_zero F p).resolve_right h.1
  have _ : Fact p.Prime := ⟨hp⟩
  let ι := ZMod.castHom (dvd_refl p) F
  let l := Nat.clog p Q
  obtain ⟨hl,le,hq,hu⟩ := pad_size e hp.one_lt h.2
  have hem : p^l ≤ 2^(2*t) := by rw [two_mul,pow_add,← e]; exact hu
  obtain ⟨a,g⟩ := small (W := W) ι f h.2.le hl hq hem
  refine ⟨l,hl,le,a,fun Γ => ?_⟩
  unfold prep
  refine (gather Γ Q).bind ?_
  intro Δ _ v
  refine (g Δ v.1).weaken ?_
  exact Nat.add_le_add (Nat.mul_le_mul hu (Nat.mul_le_mul le (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ le) 4)))))
    (Nat.mul_le_mul_left _ (label_mono le))

end
end Seed
end Delta
