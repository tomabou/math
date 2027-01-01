import GeneralMatching.Scan

/-!
# §4, §6　試行の償却解析

解の数学的な検査に使う印の個数 t はプログラムの引数ではない。
成功すると pending が少なくとも一減る。失敗すると一度だけ N 回分の
探索の余裕が必要になり、その平均は試行直前の各状態で一回分以下になる。
-/
namespace GM.Schedule
open WM.Machine
open Coins
open scoped BigOperators
noncomputable section
variable {X σ : Type}

abbrev Invariant (X σ : Type) := Control X → σ → ℕ → Prop

def pre (G : Graph) (v : Control X) (r : Draw G) : Update X := (G.input,v,row r)
def missed (G : Graph) (z : Option (ℕ × X)) := if z.isSome then 0 else G.n

/-- Local preservation statement for one trial, before testing the stopping rule. -/
def Preserved (G : Graph) (I : Invariant X σ) (v : Control X) (t : ℕ)
    (result : Option (ℕ × X) × σ) : Prop :=
  match result.1 with
  | none => I v result.2 t
  | some (d',x') => ∃ u, Phase.Success G.n v.1 v.2.1 t d' u ∧
      I (Phase.next v.1 d',d',x') result.2 (Phase.reset v.1 d' u)

/-- The obligations concern only initialization, a single update from a
fixed state and cleanup. In particular no bound on the number of trials
or on the full program's success probability is assumed. -/
structure Local (K : Kernel X σ) (G : Graph) (I : Invariant X σ) (B : ℕ) : Prop where
  start : ∀ s, I (G.n,G.n,(K.init G.input s).1) (K.init G.input s).2 0 ∧
    K.startCode.time G.input s ≤ B
  update : ∀ v s t, I v s t → Phase.Valid G.n v.1 v.2.1 t → G.n < v.1*v.1 →
    ∀ r : Draw G, Preserved G I v t (K.attempt (pre G v r) s) ∧
      K.updateCode.time (pre G v r) s ≤ B
  rare : ∀ v s t, I v s t → Phase.Valid G.n v.1 v.2.1 t → G.n < v.1*v.1 →
    (𝔼 r : Draw G, (missed G (K.attempt (pre G v r) s).1 : ℝ)) ≤ 1
  finish : ∀ v s t, I v s t → Phase.Valid G.n v.1 v.2.1 t →
    Cheapest G (K.finish (G.input,v) s).1 ∧ K.endCode.time (G.input,v) s ≤ (v.2.1+1)*B

def pending (n k d t : ℕ) : ℕ :=
  if k*k ≤ n then 0 else Phase.remaining n k d t + 1

def credit (n B : ℕ) (u : Status X) (t : ℕ) : ℕ :=
  if u.1 then (n+1)*B
  else (n.sqrt+1)*B + pending n u.2.1 u.2.2.1 t * (2*B+203)

def Budget (G : Graph) (I : Invariant X σ) (B : ℕ) (x : Acc X σ) (j b : ℕ) : Prop :=
  ∃ t, I x.1.2 x.2 t ∧ Phase.Valid G.n x.1.2.1 x.1.2.2.1 t ∧
    (x.1.1 = true ∨ pending G.n x.1.2.1 x.1.2.2.1 t ≤ j) ∧ b = credit G.n B x.1 t

def Final (K : Kernel X σ) (G : Graph) (B : ℕ) (x : Acc X σ) :=
  Cheapest G (K.finish (G.input,x.1.2) x.2).1 ∧ finishTime K G.input x ≤ (G.n+1)*B

variable {K : Kernel X σ} {G : Graph} {I : Invariant X σ} {B : ℕ}

theorem Local.beginBudget (h : Local K G I B) (s : σ) :
    Budget G I B (beginAt K G.input s) (Phase.fuel G.n)
      (credit G.n B (beginAt K G.input s).1 0) := by
  refine ⟨0,(h.start s).1,Phase.initial G.n,.inr ?_,rfl⟩
  change pending G.n G.n G.n 0 ≤ _
  unfold pending
  split
  · omega
  · exact Phase.enough ..

theorem Local.last (h : Local K G I B) (x : Acc X σ) (b : ℕ) (hx : Budget G I B x 0 b) :
    Final K G B x ∧ finishTime K G.input x ≤ b := by
  obtain ⟨t,hi,hv,hr,rfl⟩ := hx
  obtain ⟨hq,ht⟩ := h.finish _ _ _ hi hv
  refine ⟨⟨hq,ht.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ (hv.below.trans hv.small)))⟩,
    ht.trans ?_⟩
  unfold credit
  split
  · exact Nat.mul_le_mul_right _ (Nat.succ_le_succ (hv.below.trans hv.small))
  · rename_i hno
    have hl := hr.resolve_left hno
    unfold pending at hl
    split at hl
    · rename_i hn
      exact le_trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ
        (hv.below.trans (Nat.le_sqrt.mpr hn)))) (Nat.le_add_right _ _)
    · omega

theorem pending_less {n k d t d' u : ℕ} (v : Phase.Valid n k d t)
    (a : Phase.Success n k d t d' u) (hn : n < k*k) :
    pending n (Phase.next k d') d' (Phase.reset k d' u) < pending n k d t := by
  rw [pending,pending,if_neg (not_le.mpr hn)]
  have := a.less v hn
  split <;> omega

theorem Local.one (h : Local K G I B) (v : Control X) (s : σ) (t j : ℕ)
    (hi : I v s t) (hv : Phase.Valid G.n v.1 v.2.1 t) (hn : G.n < v.1*v.1)
    (hw : pending G.n v.1 v.2.1 t ≤ j+1) (r : Draw G) :
    let y := stepRun K G.input ((false,v),s) (row r)
    ∃ b', Budget G I B y.val j b' ∧
      y.time + b' + B ≤ credit G.n B (false,v) t +
        missed G (K.attempt (pre G v r) s).1 * B := by
  dsimp only
  have active : ¬idle G.n (false,v) := by simp [idle,hn]
  obtain ⟨hy,ht⟩ := h.update v s t hi hv hn r
  have hb := P.body_active K (G.input,(false,v),row r) s active
  have bound : (stepRun K G.input ((false,v),s) (row r)).time ≤ B+203 := by
    rw [step_time]
    exact (Nat.add_le_add_right (hb.trans (Nat.add_le_add_right ht _)) 18).trans_eq
      (by omega)
  rw [step_value,body]
  simp only [Graph.input] at bound
  simp only [Graph.input,if_neg active]
  change ∃ b', Budget G I B (advance v (K.attempt (pre G v r) s).1,
      (K.attempt (pre G v r) s).2) j b' ∧ _
  cases he : (K.attempt (pre G v r) s).1 with
  | none =>
    simp only [Preserved,he] at hy
    refine ⟨_,⟨t,hy,hv,.inl rfl,rfl⟩,?_⟩
    have hp : 1 ≤ pending G.n v.1 v.2.1 t := by
      rw [pending,if_neg (not_le.mpr hn)]; omega
    have hc := Nat.mul_le_mul_right (2*B+203) hp
    simp only [advance,credit,Option.elim,if_true,Bool.false_eq_true,if_false,missed,
      Option.isSome_none,Nat.succ_mul] at *
    omega
  | some w =>
    obtain ⟨d',x'⟩ := w
    simp only [Preserved,he] at hy
    obtain ⟨u,ha,hx⟩ := hy
    have hl := pending_less hv ha hn
    refine ⟨_,⟨_,hx,ha.valid hv,.inr (show pending _ _ _ _ ≤ j by
      exact Nat.le_of_lt_succ (hl.trans_le hw)),rfl⟩,?_⟩
    have hc := Nat.mul_le_mul_right (2*B+203) hl
    rw [Nat.succ_mul] at hc
    simp only [advance,credit,Option.elim,Bool.false_eq_true,if_false,missed,
      Option.isSome_some,if_true,zero_mul]
    omega

end
end GM.Schedule
