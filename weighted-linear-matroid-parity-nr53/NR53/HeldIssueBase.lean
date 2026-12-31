import NR53.HeldCommand

/-! Fixed projections and cost of answering a command. Only the selected query branch evaluates its scalar accesses. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Held.Online
open Finset Windows.Pending
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j h r s t w c : ℕ} {B A : Grid F}
variable {δ : ℝ} {b o : Bool} {l : ℕ} {z : Frame F}
variable {x : I → X} {f : X → Frame F} {q : X → Command F} {s₁ k₁ : X → ℕ}
  {cap cs : I → ℕ}

theorem fixed_marker (a : Fixed F q) : Fixed F (fun x => marker (q x)) := by
  have t := a.fst.fst.snd.eq (Fixed.num 0)
  exact ((a.fst.fst.fst.pair t).pair a.fst.snd).pair
    (((Fixed.by_test t a.snd.fst.fst.fst (Fixed.num 0)).pair (Fixed.num 0)).pair
      ((Fixed.lit 0).pair (a.snd.snd.fst.pair (Fixed.lit 0).empty)))

theorem fixed_idle : Fixed F (fun _ : X => (idle : Answers F)) :=
  (Fixed.lit 0).pair ((Fixed.lit 0).pair ((Fixed.lit 0).pair ((Fixed.lit 0).pair (.lit 0))))

theorem fixed_ask (v : Fixed F f) (a : Fixed F q) :
    Fixed F (fun x => ask (f x) (q x)) :=
  (v.pair a.snd.snd.snd.fst).pair (a.snd.fst.fst.pair a.snd.snd.snd.snd)

theorem response_paid (v : Fixed F f) (a : Fixed F q)
    (h : Budget T) (e : ∀ i, Stored (f (x i)) (cap i))
    (r : ∀ i, Admits (f (x i)) (q (x i))) (l : ∀ i, (cap i:ℝ) ≤ T i) :
    Paid F x (fun i => response (f (x i)) (q (x i))) T := by
  unfold response
  apply Paid.choose h ((a.fst.fst.snd.lt (Fixed.num 4)).paid x h)
  · exact fixed_idle.paid _ (fun j => h j.1)
  · let J := {i // decide (tag (q (x i)) < 4) = false}
    have g (j : J) := (r j.1).query (Nat.le_of_not_gt (of_decide_eq_false j.2))
    apply ((fixed_ask v a).paid (fun j : J => x j.1) (fun j => h j.1)).seq
    exact report_paid _ (fun j => cap j.1) (fun j => (g j).safe (e j.1))
      (fun j => h j.1) (fun j => l j.1)

/-! One worked side of a departing pair is charged its actual opposite dimension. In particular a column pair pays the row count even on wide inputs. -/
def extra (n p : ℕ) (q : Command F) := if tag q = 1 then span p n (dir q) else 0
def localCost (n p w : ℕ) (q : Command F) :=
  debit n p w (marker q) + (extra n p q:ℝ)*(w+1:ℝ)

theorem debit_le (n p w : ℕ) (q : Command F) :
    debit n p w (marker q) ≤ localCost n p w q :=
  le_add_of_nonneg_right (by positivity)

theorem peel_le (n p w : ℕ) {q : Command F} (e : tag q = 1) :
    (span p n (dir q):ℝ)*(w+1:ℝ) ≤ localCost n p w q := by
  rw [localCost,extra,ite_eq_left e]
  exact le_add_of_nonneg_left (zero_le_one.trans (one_debit ..))

theorem update_paid (v : Fixed F f) (a : Fixed F q)
    (e : ∀ i, Stored (f (x i)) (cap i)) (r : ∀ i, Admits (f (x i)) (q (x i)))
    (l : ∀ i, localCost (f (x i)).1.1 (f (x i)).1.2 (cap i) (q (x i)) ≤ T i) :
    Paid F x (fun i => update (f (x i)) (q (x i))) T := by
  have p (i : I) := (debit_le ..).trans (l i)
  have h : Budget T := fun i => (one_debit ..).trans (p i)
  have u := a.fst.snd.fst
  have j := a.snd.fst.fst.fst
  have t := a.snd.fst.fst.snd
  have k := a.fst.fst.snd
  unfold update
  apply Paid.choose h ((k.eq (Fixed.num 0)).paid x h)
  · let J := {i // decide (tag (q (x i)) = 0) = true}
    have g (y : J) := big_debit (f (x y.1)).1.1 (f (x y.1)).1.2 (cap y.1)
      (a:=marker (q (x y.1))) (dir (q (x y.1))) y.2
    exact release_paid (x:=fun y : J => x y.1) v u a.fst.snd.snd j a.snd.snd.fst
      (fun y => h y.1) (fun y => e y.1) (fun y => ((r y.1).send (of_decide_eq_true y.2)).inside)
      (fun y => (g y).1.trans (p y.1)) (fun y => (g y).2.trans (p y.1))
  · let J := {i // decide (tag (q (x i)) = 0) = false}
    have b : Budget (fun i : J => T i.1) := fun i => h i.1
    apply Paid.choose b ((k.eq (Fixed.num 1)).paid (fun y : J => x y.1) b)
    · exact peel_paid v u j t (fun y => b y.1) (fun y => e y.1.1)
        (fun y => (r y.1.1).pair (of_decide_eq_true y.2))
        (fun y => (peel_le _ _ _ (of_decide_eq_true y.2)).trans (l y.1.1))
    · exact (((k.eq (Fixed.num 2)).branch (fixed_rotate v u j t a.snd.fst.snd.snd)
        ((k.eq (Fixed.num 3)).branch (fixed_shear v u j t a.snd.fst.snd.fst) v))).paid
        _ (fun y => b y.1)

/-! Charge a boundary flush once before the command. Every scalar report access and each compensated assignment is charged by the short-list length. -/
def cost (δ : ℝ) (z : Frame F) (s c k : ℕ) (q : Command F) :=
  fee δ z.1.1 z.1.2 s c k z.2.1 (marker q) +
    (extra z.1.1 z.1.2 q:ℝ)*localFee s c

theorem fee_cost (δ : ℝ) (z : Frame F) (s c k : ℕ) (q : Command F) :
    fee δ z.1.1 z.1.2 s c k z.2.1 (marker q) ≤ cost δ z s c k q :=
  le_add_of_nonneg_right (by unfold localFee;positivity)

theorem one_cost (δ : ℝ) (z : Frame F) (s c k : ℕ) (q : Command F) :
    1 ≤ cost δ z s c k q := (one_fee ..).trans (fee_cost ..)

theorem local_cost (δ : ℝ) (z : Frame F) (s c k : ℕ) (q : Command F) :
    localCost z.1.1 z.1.2 (c*s) q ≤ cost δ z s c k q :=
  add_le_add (debit_fee ..) le_rfl

theorem issue_paid (a : 0 < δ) (v : Fixed F f) (b : Fixed F s₁) (g : Fixed F k₁)
    (l : Fixed F q) (e : ∀ i, Stored (f (x i)) (cap i)) (r : ∀ i, Admits (f (x i)) (q (x i)))
    (p : ∀ i, Ready (f (x i)).1.1 (f (x i)).1.2 (s₁ (x i)) (cs i) (f (x i)).2.1) :
    Paid F x (fun i => issue (f (x i)) (s₁ (x i)) (k₁ (x i)) (q (x i)))
      (fun i => cost δ (f (x i)) (s₁ (x i)) (cs i) (k₁ (x i)) (q (x i))) := by
  let U := fun i => cost δ (f (x i)) (s₁ (x i)) (cs i) (k₁ (x i)) (q (x i))
  have h : Budget U := fun _ => one_cost ..
  have u := before_paid (input:=x) a v.fst.fst v.fst.snd b g v.snd.fst (fixed_marker l) p
  have m := Fixed.var (F:=F) (X:=X × Board F)
  have c := (m.fst.seq v.fst).pair (m.snd.pair (m.fst.seq v.snd.snd))
  have t := (Paid.input.pair (u.mono (U:=U) (fun i => fee_cost ..))).thenFixed c h
  have j := Fixed.var (F:=F) (X:=X × Frame F)
  have y (i) := Stored.refreshed (k:=k₁ (x i)) (q:=q (x i)) (e i) (p i)
  apply (Paid.input.pair t).seq
  exact (response_paid j.snd (j.fst.seq l) h y (fun i => (r i).refresh)
    (fun i => (le_add_of_nonneg_right zero_le_one).trans
      ((length_debit ..).trans ((debit_fee ..).trans (fee_cost ..))))).pair
    (update_paid j.snd (j.fst.seq l) y (fun i => (r i).refresh) (fun i =>
      local_cost δ (f (x i)) (s₁ (x i)) (cs i) (k₁ (x i)) (q (x i))))

/-! At the end materialize the base once and apply both remaining direction arrays. This needs one pass over the rectangle after the last pending products have been evaluated. -/
def emit (n p s : ℕ) (z : Frame F) :=
  rectangle n p (express (finish n p s z.2.1) z.2.2.1 z.2.2.2)

theorem emit_eq (d : z.1 = (n,p)) (v : Stored z w) (e : Ready n p s c z.2.1)
    (a : i < n) (l : j < p) : emit n p s z i j = Held.view z i j := by
  rw [emit,rectangle_in _ a l]
  have t := v.left
  have u := v.right
  rw [d] at t u
  exact probe_congr (t i a) (u j l) (fun _ h _ g => e.finish_eq h g)

theorem emit_paid {n₁ p₁ : X → ℕ} (v : 0 < δ) (a : Fixed F f)
    (m : Fixed F n₁) (n : Fixed F p₁) (b : Fixed F s₁)
    (e : ∀ i, Ready (n₁ (x i)) (p₁ (x i)) (s₁ (x i)) (cs i) (f (x i)).2.1) :
    Paid F x (fun i => emit (n₁ (x i)) (p₁ (x i)) (s₁ (x i)) (f (x i)))
      (fun i => expense δ (n₁ (x i)) (p₁ (x i)) (s₁ (x i)) (cs i) (mass (f (x i)).2.1)) := by
  have p := finish_paid (a:=x) v m n b a.snd.fst e
  have g := Fixed.var (F:=F) (X:=X × Grid F)
  have t := Fixed.var (F:=F) (X:=((X × Grid F) × ℕ) × ℕ)
  have z := t.fst.fst.fst.seq a.snd.snd
  have u := z.fst.get t.fst.snd
  have d := z.snd.get t.snd
  have l := t.fst.fst.snd.get u.fst.fst
  have r := t.fst.fst.snd.get u.fst.snd
  have q := fixed_mix u (fixed_mix d (l.get d.fst.fst) (l.get d.fst.snd))
    (fixed_mix d (r.get d.fst.fst) (r.get d.fst.snd))
  exact (Paid.input.pair p).seq ((g.fst.seq m).payRect (g.fst.seq n) q _
    (fun i => (e i).budget v.le) (fun i => (e i).rectangle v.le))

end NR53.Held.Online
