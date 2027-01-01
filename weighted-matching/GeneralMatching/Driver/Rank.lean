import GeneralMatching.Driver.Spec

/-!
同じプログラム状態に複数の証人があり得るので、残りの仕事量には
その最小値を用いる。最小値の選択は停止と費用の証明だけに現れる。
-/
namespace GM.Driver
open WM WM.Machine WM.Machine.Code
noncomputable section

def Active (E : Walk.Context) (G : Network) (d : ℕ) (X : Walk.State) :=
  ∃ M, Walk.Good E G d X M

def Done (E : Walk.Context) (G : Network) (d : ℕ) (a : Finish.Situation) :=
  2 ≤ d ∧ Finish.Valid E.1.1 G a (d-2)

def rank (E : Walk.Context) (G : Network) (d : ℕ) (X : Walk.State) :=
  sInf {k : ℕ | ∃ M, Walk.Good E G d X M ∧ 3 * Walk.rank E G X M = k}

def rate (n : ℕ) := 50000010*square n
def pay (E : Walk.Context) (G : Network) (d : ℕ) (X : Walk.State) :=
  rate E.1.1 * rank E G d X

variable {E : Walk.Context} {G : Network} {d : ℕ} {X Y : Walk.State} {M : Walk.World}
  {step : Walk.Context × Walk.State → Next} {p : Code ℝ step}

theorem rank_le (h : Walk.Good E G d X M) : rank E G d X ≤ 3 * Walk.rank E G X M :=
  Nat.sInf_le (s:={k : ℕ | ∃ M, Walk.Good E G d X M ∧ 3 * Walk.rank E G X M = k}) ⟨_,h,rfl⟩

theorem Active.minimum (h : Active E G d X) :
    ∃ M, Walk.Good E G d X M ∧ 3 * Walk.rank E G X M = rank E G d X := by
  obtain ⟨M,w⟩ := h
  exact Nat.sInf_mem (s:={k : ℕ | ∃ M, Walk.Good E G d X M ∧ 3 * Walk.rank E G X M = k})
    ⟨_,M,w,rfl⟩

theorem Active.limit (h : Active E G d X) (u : Walk.Resources E G) :
    rank E G d X ≤ 42*2^E.1.1 := by
  obtain ⟨M,w⟩ := h
  exact (rank_le w).trans ((Nat.mul_le_mul_left 3 (w.rank_limit u)).trans_eq
    (by rw [←Nat.mul_assoc]))

theorem Active.positive (h : Active E G d X) (u : Walk.Resources E G) (pos : 0 < d) :
    0 < E.1.1 := by
  obtain ⟨M,w⟩ := h
  have cnt : d ≤ M.F.R.card := by
    rw [←w.scene.legal.count]
    exact Finset.card_le_card (Finset.filter_subset ..)
  have := w.toFoundation.bound
  have room := u.room
  apply Nat.pos_of_ne_zero
  intro eq
  rw [eq,pow_zero] at room
  omega

/-- 実際にループへ渡す一歩。環境は初回の状態と一緒に固定しておく。 -/
def tick (p : Code ℝ step) :
    Code ℝ (fun x : (Walk.Context × Walk.State) × Walk.State => step (x.1.1,x.2)) :=
  (arg.fst.fst.pair arg.snd).seq p

theorem tick_time (p : Code ℝ step) {c : ℕ} (size : 0 < E.1.1) (hc : 1 ≤ c)
    (time : p.time (E,Y) ≤ 50000000*square E.1.1*c) :
    (tick p).time ((E,X),Y) + 6 ≤ rate E.1.1*c := by
  have := Nat.mul_le_mul_left (square E.1.1) hc
  have := square_le E.1.1
  unfold tick rate; scalar_time
  simp only [Nat.mul_assoc,Nat.mul_one] at *
  omega

theorem advance (a : Works p) (u : Walk.Resources E G) (pos : 0 < d)
    (h : Active E G d Y) :
    Continues (Active E G d) (Done E G d) (rank E G d) (pay E G d)
      (fun _ => 0) (fun _ => rate E.1.1 * 2^E.1.1) Y ((tick p).time ((E,X),Y)) (step (E,Y)) := by
  obtain ⟨M,w,eq⟩ := h.minimum
  obtain ⟨c,ok,hc,time⟩ := a u w pos
  have ht := tick_time (X:=X) p (h.positive u pos) hc time
  cases r : step (E,Y) with
  | inl Z =>
    rw [r] at ok
    obtain ⟨N,v,bound⟩ := ok
    have le := (Nat.add_le_add_right (rank_le v) c).trans (bound.trans_eq eq)
    refine ⟨⟨N,v⟩,by omega,?_⟩
    have t := Nat.mul_le_mul_left (rate E.1.1) le
    rw [Nat.mul_add] at t
    unfold pay; omega
  | inr z =>
    rw [r] at ok
    obtain ⟨le,valid,bound⟩ := ok
    refine ⟨⟨le,valid⟩,?_⟩
    have := ht.trans (Nat.mul_le_mul_left (rate E.1.1) bound)
    dsimp only; omega

end
end GM.Driver
