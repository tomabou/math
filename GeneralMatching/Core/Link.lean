import GeneralMatching.Core.Pay

/-! 正規化された任意のグラフに対して、同じプログラムで各試行の予算を満たす。 -/
namespace GM
open WM WM.Machine WM.Machine.Code Schedule
noncomputable section
open scoped BigOperators
namespace Cleanup
variable {J : Graph} {n Q k d a H : ℕ} {u : Stage} {p : Near.Plan}

def tracks (n : ℕ) (G : Network) : Invariant Stage Unit :=
  fun v _ t => Tracks n G v.2.2 v.1 v.2.1 t

theorem preserved {G : Network} (h : G.V.card = J.n) (v : Control Stage)
    (s : Unit) (t : ℕ) (hv : tracks n G v s t) (z : Verdict)
    (f : Accepted G n v.1 v.2.1 t z) :
    Preserved J (tracks n G) v t (z,s) := by
  cases z with
  | none => exact hv
  | some q =>
    obtain ⟨u,succ,t'⟩ := f q rfl
    rw [h] at succ
    exact ⟨u,succ,t'⟩

theorem local_spec (c : Cleanup) (h : Normal J)
    (eq : depthFor H J.n J.m = n) (good : Near.Good p n) :
    Local (c.kernel p H) J (tracks n h.net) (c.budget p n) := by
  have g := h.instance_ok.limits H
  have hh := (Directed.level_spec H (6*dimension J.n J.m)).1
  change H ≤ depthFor H J.n J.m at hh
  rw [eq] at g hh
  have cap := g.size.capacity
  have hei : height H J.input = n := eq
  constructor
  · intro s
    change Tracks n h.net (init H J.input) J.n J.n 0 ∧
      (Cmd.pure (Proto.init H)).time J.input s ≤ _
    rw [Cmd.time_pure]
    constructor
    · unfold init; rw [hei]; exact initial_spec g
    exact (Proto.init_cost H J.input n hei cap hh (g.length.trans cap)).trans
      (Nat.le_add_left ..)
  · intro v s t hv ok active x
    obtain ⟨f,ht⟩ := (attempt_spec g good hv ok active).1 x
    refine ⟨preserved g.v v s t hv (trial p H (pre J v x)) ?_,?_⟩
    · unfold trial pre; dsimp only; rw [hei]; exact f
    change (Cmd.pure (Proto.trial p H)).time (J.input,v,Coins.row x) s ≤ _
    rw [Cmd.time_pure]
    apply (Proto.trial_cost p H J.input v (Coins.row x) n hei cap hh).trans
    exact Nat.add_le_add_right (ht.trans (Nat.le_add_right _ _)) _
  · intro v s t hv ok active
    have hrare := (attempt_spec g good hv ok active).2
    change (𝔼 x : Coins.Draw J, (missed J (trial p H (pre J v x)) : ℝ)) ≤ 1
    unfold trial pre; dsimp only; rw [hei]; exact hrare
  · intro v s t hv _
    obtain ⟨minim,ht⟩ := c.spec g hv
    change Cheapest J (c.finish H (J.input,v)) ∧
      (Cmd.pure (Proto.finish c H)).time (J.input,v) s ≤ _
    rw [Cmd.time_pure]
    constructor
    · unfold finish; dsimp only; rw [hei]
      exact h.fetch_ok ((show J.m ≤ _ by have := g.slots; omega).trans cap) minim
    have len := minim.1.card
    rw [g.v] at len
    have less := g.slots
    apply (Proto.end_cost c H J.input v n hei cap hh (by simp only [Graph.input]; exact le_trans (by omega) cap)).trans
    apply (Nat.add_le_add_right ht _).trans
    unfold budget
    rw [Nat.mul_add, Nat.mul_add]
    have := Nat.le_mul_of_pos_left (extra n) (by omega : 0 < v.2.1 + 1)
    omega


/-- パラメータは全入力に共通。表の深さだけが入力の大きさで変わる。 -/
structure Tuned (c : Cleanup) (p : Near.Plan) (H : ℕ) (ε C : ℝ) : Prop where
  nonneg : 0 ≤ C
  levels : ∀ n ≥ H, Near.Good p n
  cost : ∀ J : Graph, Normal J →
    (c.budget p (depthFor H J.n J.m) : ℝ) ≤ C * perTrial ε J

theorem parameters (c : Cleanup) {ε : ℝ} (hε : 0 < ε) : ∃ p H C, Tuned c p H ε C := by
  obtain ⟨k,hk,expo⟩ := Near.Cost.choose (half_pos hε)
  let p : Near.Plan := ⟨k,hk⟩
  obtain ⟨H,hH⟩ := Trans.threshold p _ (c.growth_budget p)
  let C := 2^H*800000*3000
  refine ⟨p,H,((4*C^(p.p+1):ℕ):ℝ),by positivity,fun _ a => (hH _ a).1,?_⟩
  intro J h
  let n := depthFor H J.n J.m
  have hb := Directed.level_spec H (6*dimension J.n J.m)
  apply Trans.estimate p.ppos expo (hH n hb.1).2
  apply hb.2.2.trans
  unfold C
  rw [Nat.mul_assoc (2^H*800000)]
  apply Nat.mul_le_mul_left
  have := h.size.1
  unfold dimension; omega


end Cleanup
end
end GM

