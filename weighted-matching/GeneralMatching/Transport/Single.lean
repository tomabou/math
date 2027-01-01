import GeneralMatching.Transport.LeafCode

/-!
一成分費用の二部輸送。出力は流量を U で割った表。二成分版で第一費用を
処理するときだけ生存辺（最適解の台を全て含む）も必要になる。
-/
namespace GM.Trans
open WM WM.Root WM.BinaryNear WM.Machine WM.Machine.Code
open WM.Flow (Changes)
noncomputable section

def solve (t : Near.Plan) (i : Task) : Leaves.Bank :=
  Leaves.solve i.1 i.2.1 i.2.2.1 (forest t i)

def P.solve (t : Near.Plan) : Code ℝ (Trans.solve t) :=
  (arg.fst.pair (arg.snd.fst.pair (arg.snd.snd.fst.pair (P.forest t)))).seq Leaves.P.solve

def fee (t : Near.Plan) (L : ℕ) :=
  BinaryNear.price L (Near.normal t L) + 330000*(L+1)*(2^L+2^L+1) + 100

variable {U L q : ℕ} {d : Changes} {l : ListE} {t : Near.Plan}

theorem solve_spec (good : Near.Good t L) (h : Data L q U d l) :
    (∃ x, FlowLP.Optimal front back l.toFinset (rhs U d) wt x ∧
      ∀ i ∈ l, Leaves.val L q (solve t (L,q,d,l)) i = normalized U x i) ∧
    (P.solve t).time (L,q,d,l) ≤ fee t L := by
  obtain ⟨ok,hf,sub,opt,spent⟩ := forest_spec good h
  obtain ⟨x,bal⟩ := ok.feasible.exists_bal
  have big : 1 ≤ L := by have := good.large; omega
  refine ⟨⟨_,opt _ bal,Leaves.solve_spec h big sub (ok.numbered.of_map _) hf bal⟩,?_⟩
  have tail := (Leaves.P.solve_time L q d (forest t (L,q,d,l))).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add h.lengthD ok.length) 1))
  unfold P.solve fee
  scalar_time
  omega

theorem fee_bound (t : Near.Plan) : Growth.Bound t.D t.degree (fee t) := by
  have power := Chain.pow_bound t.Dpos
  have small := (((Growth.Bound.log t.D).plus 1).times 330000).mul ((power.add power).plus 1)
  exact (((BinaryNear.price_bound t).add small).plus 100).cast (by unfold Near.Plan.degree; omega)

/-- Fixed padding of the level absorbs the exceptional small sizes. The
algorithm is uniform in the actual graph, including an empty edge list. -/
theorem threshold (t : Near.Plan) (f : ℕ → ℕ) (hf : Growth.Bound t.D t.degree f) :
    ∃ H : ℕ, ∀ L ≥ H, Near.Good t L ∧ f L ^ t.p ≤ (2^L)^(t.p+1) := by
  obtain ⟨a,ha⟩ := Near.eventual t
  obtain ⟨b,hb⟩ := hf.compare t.Dpos t.slack
  exact ⟨a+b,fun L h => ⟨ha L (by omega),hb L (by omega)⟩⟩

theorem estimate {C k m T : ℕ} {ε : ℝ} (p : 0 < k) (exp : 1 ≤ (k:ℝ)*ε)
    (ht : T^k ≤ (2^L)^(k+1)) (size : 2^L ≤ C*(m+1)) :
    (T:ℝ) ≤ ((4*C^(k+1):ℕ):ℝ) * (1+(m:ℝ)^(1+ε)) := by
  apply WM.Near.Cost.real (p:=k) _ p exp
  apply ht.trans
  rw [← mul_pow]
  exact Nat.pow_le_pow_left size _

end
end GM.Trans
