import Rank2.Large.Transition

/-! Both counters are unrolled. Each successful trial transition
increases either j, the rank lower bound, or i, the panel number.
A final unsuccessful inspection pays the last panel. Each boundary
is tested by an index increment, a comparison and a charged branch. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Trial
open Matrix Finset Module Run Code Scheme Polynomial

variable {d m s q c b : ℕ} {I J C U B K : Type}
  [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] [Fintype C] [Online.Address C] [Fintype U] [Online.Address U] [Fintype B] [Online.Address B]
  [Field K] [DecidableEq K] [DecidableEq I] [DecidableEq J] [DecidableEq B]
  [DecidableEq C] [DecidableEq U] {g : Gauge K} {z : Fin d → K}
  {D : Instance m I J K} {A : C × Bool → Matrix U (Line m) K}
  {P : Program d m s q c I J C U B} {M : Label m C}

variable {t t' t'' : Control m s I J C U K} {i i' : Fin c} {j : ℕ} {x : Fin m → K}
  {y y' y'' : History m s q I J B K} {v v' v'' : View m I J C U}
  {a a' a'' : Request m I B}
variable {f : Bool} {fuel : ℕ}

abbrev Loop (d m s q c : ℕ) (I J C U B : Type) :=
  Fin c → ℕ → View m I J C U → Slots m q J B →
    Flow (Desk d m s q I J C U B) (Point m) Bool

def stop (f : Bool) : Flow (Desk d m s q I J C U B) (Point m) Bool :=
  .exec (.seq .fst (.seq .fst .snd)) f

def limit {W : Wire} (a b : ℕ) : Code W Flag :=
  .le (.number a) (.plus (.number b) (.number 1))

theorem limit_ok {W : Wire} (a b : ℕ) (h : K → ℕ) (u : W K) :
    Tests (limit a b) h u (a ≤ b+1) 5 0 :=
  ⟨_,decide_eq_true_iff,⟨rfl,le_rfl,le_rfl⟩⟩

def proceed (P : Program d m s q c I J C U B) (r : Loop d m s q c I J C U B)
    (i : Fin c) (j : ℕ) (u : Branch m q I J C U B) :
    Flow (Desk d m s q I J C U B) (Point m) Bool :=
  if u.2.2 then r i (j+1) u.1 u.2.1
  else Flow.test (limit c i.val) (stop false)
    (if hi : i.val + 1 < c then
      let i' : Fin c := ⟨i.val+1,hi⟩
      (refresh P u.1 i').bind fun v => r i' j v u.2.1
    else stop false)

def loop (P : Program d m s q c I J C U B) (M : Label m C) :
    ℕ → Loop d m s q c I J C U B
  | 0 => fun _ _ _ _ => stop false
  | fuel+1 => fun i j v r =>
    Flow.test (limit (P.steps+1) j) (stop true)
      ((transition P M v r).bind (proceed P (loop P M fuel) i j))

def budget (P : Program d m s q c I J C U B) (fuel : ℕ) (i : Fin c) :=
  fuel*(nextCost P + 6) + (c-i.val)*(10*P.W+6)

def loopPeak (P : Program d m s q c I J C U B) (b : ℕ) :=
  max (nextPeak P b) (refreshPeak P b)

def Done (P : Program d m s q c I J C U B) (M : Label m C) (g : Gauge K) (b : ℕ)
    (z : Fin d → K) (D : Instance m I J K) (i : Fin c) (x : Fin m → K)
    (t : Control m s I J C U K) (y : History m s q I J B K)
    (fuel : ℕ) (p : Flow (Desk d m s q I J C U B) (Point m) Bool) :=
  ∃ x' f t' y', Next t t' y y' ∧ t'.site.W.card ≤ P.maximum ∧
    Verdict D M.S g b P.steps P.rate x' f ∧
    Flow.Holds p (height g) (desk P z D i x t y) x' f
      (budget P fuel i + credit P t t' y y') (loopPeak P b)

def Completes (P : Program d m s q c I J C U B) (M : Label m C) (g : Gauge K) (b : ℕ)
    (z : Fin d → K) (D : Instance m I J K) (A : C × Bool → Matrix U (Line m) K)
    (fuel : ℕ) (r : Loop d m s q c I J C U B) :=
  ∀ {i j x t y}, State P M g b D A i j x t y → P.steps+c ≤ fuel+(j+i.val) →
    Done P M g b z D i x t y fuel (r i j t.toView y.slots)

omit [DecidableEq I] [DecidableEq J] [DecidableEq B] [DecidableEq C] [Online.Address J] [Online.Address C] [Online.Address B] in
theorem stop_ok (h : State P M g b D A i j x t y)
    (hv : Verdict D M.S g b P.steps P.rate x f)
    {p : Flow (Desk d m s q I J C U B) (Point m) Bool}
    {q : Code (Desk d m s q I J C U B) Flag}
    (ht : Meets (q.run (height g) (desk P z D i x t y)) true 5 0) :
    Done P M g b z D i x t y fuel (Flow.test q (stop f) p) := by
  refine ⟨x,f,t,y,.refl _ _,Control.size h.position h.steps,hv,?_⟩
  have hc := Nat.le_mul_of_pos_left (10*P.W+6) (show 0 < c-i.val by omega)
  refine Flow.Holds.weaken (Flow.test_yes ht (Flow.exec_spec
    (w := 0) (b := 0) ⟨rfl,le_rfl,le_rfl⟩ f)) ?_ (Nat.zero_le _)
  unfold budget
  omega

variable {r : Loop d m s q c I J C U B}
omit [DecidableEq I] [DecidableEq J] [DecidableEq B] [DecidableEq C] [Online.Address J] [Online.Address C] [Online.Address B] in
theorem proceed_ok (he : Equipped P M g b z D A)
    (ih : Completes P M g b z D A fuel r)
    (h : Decision P M g b D A i j x t y f) (hk : P.steps+c ≤ fuel+1+(j+i.val)) :
    Done P M g b z D i x t y fuel (proceed P r i j (t.toView,y.slots,f)) := by
  cases f with
  | true =>
    rw [Decision] at h
    exact ih h (by omega)
  | false =>
    rw [Decision] at h
    dsimp only [proceed,Bool.false_eq_true,↓reduceIte]
    have hb := limit_ok c i.val (height g) (W := Desk d m s q I J C U B)
      (desk P z D i x t y)
    by_cases hi : i.val+1 < c
    · rw [dite_eq_left hi]
      let i' : Fin c := ⟨i.val+1,hi⟩
      obtain ⟨t',hn,hw,ht,hs,h₁⟩ := refresh_ok he h.1.controls h.1.log i' x
      have hh := h.1.more h.2 (i' := i') rfl hw ht hs
      obtain ⟨x',f',t'',y'',hn',hw',hr,h₂⟩ := ih hh (by dsimp [i']; omega)
      refine ⟨x',f',t'',y'',hn.trans hn',hw',hr,Flow.Holds.weaken
        (Flow.test_no (hb.no (by omega)) (Flow.Holds.bind
          (f := fun v => r i' j v y.slots) h₁ h₂)) ?_
        (max_le (Nat.zero_le _) (max_le (le_max_right ..) le_rfl))⟩
      have heq := credit_join P hn hn'
      have hx : budget P fuel i = budget P fuel i' + (10*P.W+6) := by
        have hy : c-i.val = c-i'.val+1 := by dsimp [i']; omega
        rw [budget,budget,hy,Nat.succ_mul,Nat.add_assoc]
      omega
    · rw [dite_eq_right hi]
      exact stop_ok h.1 (f := false) (h.1.tested.complete h.2 hi) (hb.yes (by omega))


theorem loop_ok (he : Equipped P M g b z D A) (fuel : ℕ) :
    Completes P M g b z D A fuel (loop P M fuel) := by
  induction fuel with
  | zero =>
    intro i j x t y h hk
    have := h.steps
    omega
  | succ n ih =>
    intro i j x t y h hk
    rw [loop]
    have hb := limit_ok (P.steps+1) j (height g) (W := Desk d m s q I J C U B)
      (desk P z D i x t y)
    by_cases hj : j = P.steps
    · subst j
      exact stop_ok h h.finish (hb.yes le_rfl)
    have hlt : ¬ P.steps+1 ≤ j+1 := by have := h.steps; omega
    obtain ⟨x',t',y',f,hn,hf,h₁⟩ := transition_ok he h (lt_of_le_of_ne h.steps hj)
    obtain ⟨u,a,t'',y'',hn',hw,hr,h₂⟩ := proceed_ok he ih hf hk
    refine ⟨u,a,t'',y'',hn.trans hn',hw,hr,Flow.Holds.weaken
      (Flow.test_no (hb.no hlt) (Flow.Holds.bind
        (f := proceed P (loop P M n) i j) h₁ h₂)) ?_
      (max_le (Nat.zero_le _) (max_le (le_max_left ..) le_rfl))⟩
    have hq := credit_join P hn hn'
    rw [budget,budget,Nat.succ_mul n]
    omega

end Rank2.Large.Trial
