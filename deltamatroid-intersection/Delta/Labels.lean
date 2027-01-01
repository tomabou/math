module

public import Delta.Sieve

/-! Code for the label table over the input field. The same table is
used for all choices of random digits in a trial. -/
@[expose] public section

namespace Delta
open Matrix Finset Function View SplitField
noncomputable section

variable {F K W : Type*} [Field F] [Field K] {p l Q : ℕ} {Γ Δ : View W F}

structure Alphabet (F K : Type*) [Field F] [Field K] (l Q : ℕ) where
  chart : Chart F K l
  value : Fin l → Fin Q → K
  inj : ∀ i, Injective (value i)

def Alphabet.Ready (a : Alphabet F K l Q) (Γ : View W F) :=
  ∀ u : Fin Q, Access a.chart Γ (fun _ => univ) fun wi => a.value wi.2 u

namespace Seed
variable [Fact p.Prime] (ι : ZMod p →+* F)

def label (M : Sq F l) (c : Fin l → ZMod p) :=
  ∑ j, (diagonal fun _ : Fin l => ι (c j)) * M ^ j.val

theorem label_enc {v : Chart F K l} {M : Sq F l} {θ : Fin l → K} (h : v.Enc M θ)
    (c : Fin l → ZMod p) :
    v.Enc (label ι M c) (fun i => Polynomial.eval₂ (v.f.comp ι) (θ i) (vector c)) := by
  have e := Chart.Enc.sum (fun j : Fin l => (v.constant (ι (c j))).mul (h.pow j.val))
  simpa only [label,eval_vec,RingHom.comp_apply] using e

def labelCost (l : ℕ) := l*(4*box l*l + 2*box l) + box l

theorem label_paid (h : Numbers Γ Q) (hp : p ≤ Q) {M : W → Sq F l} (hm : Γ.Mat M)
    (c : Fin l → ZMod p) :
    BuildMat raw Γ (labelCost l) fun w => label ι (M w) c := by
  let T := fun (j : Fin l) (w : W) => (diagonal fun _ : Fin l => ι (c j)) * M w ^ j.val
  have ht (j) : BuildMat raw Γ (4*box l*l + 2*box l) (T j) := by
    have hb := j.isLt.le.trans ((Nat.lt_two_pow_self (n := l)).le)
    refine (powering hm hb).bind ?_
    intro Δ d hM
    exact product (scalar ((h.prime ι hp (c j)).mono d)) hM
  have z := Plan.uniform (P := fun j Δ => Δ.Mat (T j))
    (fun _ _ _ e u => u.mono e) ht
  rw [Fintype.card_fin] at z
  refine z.bind ?_
  intro Δ _ t
  have e : Fintype.card (Fin l)*Fintype.card (Fin l)*l ≤ box l := by simpa using cube l
  refine Plan.weaken ?_ e
  apply matrix
  intro i j
  have s := Build.total (n := 0) (r := raw) (f := fun k w => T k w i j) fun k => (t k i j).build
  rw [Fintype.card_fin,Nat.zero_add,Nat.mul_one] at s
  exact s.congr fun w _ => (Matrix.sum_apply i j univ (fun k => T k w)).symm

include ι in
theorem small [IsAlgClosed K] (f : F →+* K) (hp : p ≤ Q) (hl : 0 < l)
    (hQ : Q ≤ p^l) {m : ℕ} (hm : p^l ≤ 2^m) :
    ∃ a : Alphabet F K l Q, ∀ (Γ : View W F), Numbers Γ Q →
      Plan raw Γ (p^l*(l*(50*box l*(m+1))) + Q*labelCost l) a.Ready := by
  have ir := selected_irred p hl
  obtain ⟨v,θ,eq,e,z⟩ := spectral ι f hl ir
  obtain ⟨encode⟩ := Embedding.nonempty_of_card_le (α := Fin Q) (β := Fin l → ZMod p)
    (by simpa using hQ)
  let a : Alphabet F K l Q := ⟨v,fun i u =>
    Polynomial.eval₂ (v.f.comp ι) (θ i) (vector (encode u)),fun i => by
      rw [eq]
      exact (distinguish ir (z i) (poly_deg _ hl) hl).comp encode.injective⟩
  refine ⟨a,?_⟩
  intro Γ h
  refine (search ι h hp hl hm).bind ?_
  intro Δ d hM
  have x := Plan.uniform (P := fun u Λ =>
    Λ.Mat fun _ : W => label ι (companion ι (selected p l)) (encode u))
    (fun _ _ _ g u => u.mono g) fun u => label_paid ι (h.mono d) hp hM (encode u)
  rw [Fintype.card_fin] at x
  exact x.post fun _ _ hx u =>
    ⟨_,hx u,fun _ _ => ⟨_,label_enc ι e (encode u),fun _ _ => rfl⟩⟩

theorem large (f : F →+* K) (h : ringChar F = 0 ∨ Q ≤ ringChar F) :
    ∃ a : Alphabet F K 1 Q, ∀ (Γ : View W F), Numbers Γ Q → a.Ready Γ := by
  let v : Chart F K 1 := ⟨f,1,by simp⟩
  have inj : Injective (fun i : Fin Q => f (i.val : F)) := by
    intro i j he
    have hm := (CharP.natCast_eq_natCast F (ringChar F)).mp (f.injective he)
    apply Fin.ext
    rcases h with h|h
    · simpa [h,Nat.ModEq] using hm
    · exact hm.eq_of_lt_of_lt (i.isLt.trans_le h) (j.isLt.trans_le h)
  exact ⟨⟨v,fun _ i => f (i.val : F),fun _ => inj⟩,fun _ u i => constant v _ (u i)⟩

end Seed
end
end Delta
