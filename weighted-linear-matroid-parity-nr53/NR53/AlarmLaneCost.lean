import NR53.AlarmShift
import NR53.AlarmLeaves

/-! Compile slope changes, shifts of the target score, forced replacement, and chronological composition using three separate offsets. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm
open Finset

section
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p r s t w c l d : ℕ}
variable {x y : X → Atom} {u v : X → Tag} {i j : X → ℕ} {a b : X → ℤ}

theorem fixed_get {Y : Type} {f : X → Triple Y} (a : Fixed F f) (l : Fixed F i) :
    Fixed F (fun t => get (f t) (i t)) :=
  (l.eq (.num 0)).by_test a.fst ((l.eq (.num 1)).by_test a.snd.fst a.snd.snd)

theorem fixed_seed : Fixed F (fun _ : X => seed) :=
  (Fixed.num 0).pair ((Fixed.num 0).pair (.int 0))

theorem fixed_force (g : Fixed F x) : Fixed F (fun t => force (x t)) :=
  ((Fixed.bit true).pair g).pair (((Fixed.bit false).pair (.num 0)).pair
    ((Fixed.int 0).pair ((Fixed.int 0).pair (.int 0))))

theorem fixed_neutral : Fixed F (fun _ : X => neutral) :=
  ((Fixed.bit false).pair fixed_seed).pair (((Fixed.bit false).pair (.num 0)).pair
    ((Fixed.int 0).pair ((Fixed.int 0).pair (.int 0))))

theorem fixed_act (e : Fixed F u) (g : Fixed F x) :
    Fixed F (fun t => act (u t) (x t)) :=
  e.fst.fst.branch e.fst.snd
    (g.fst.pair ((e.snd.fst.fst.branch e.snd.fst.snd g.snd.fst).pair
      (g.snd.snd.plus (fixed_get e.snd.snd g.snd.fst))))

theorem fixed_compose (e : Fixed F u) (g : Fixed F v) :
    Fixed F (fun t => compose (u t) (v t)) := by
  have l (i : ℕ) := (fixed_get g.snd.snd (Fixed.num i)).plus
    (fixed_get e.snd.snd (g.snd.fst.fst.branch g.snd.fst.snd (Fixed.num i)))
  have b := (l 0).pair ((l 1).pair (l 2))
  exact e.fst.fst.branch e (g.fst.fst.branch (fixed_force (fixed_act e g.fst.snd))
    (((Fixed.bit false).pair fixed_seed).pair
      ((e.snd.fst.fst.branch e.snd.fst g.snd.fst).pair b)))

theorem fixed_change (h : Fixed F i) : Fixed F (fun t => change (i t)) :=
  fixed_neutral.fst.pair (((Fixed.bit true).pair h).pair fixed_neutral.snd.snd)

theorem fixed_shift (h : Fixed F a) : Fixed F (fun t => shift (a t)) :=
  fixed_neutral.fst.pair (fixed_neutral.snd.fst.pair (h.pair (h.pair h)))

theorem fixed_advance (h : Fixed F i) : Fixed F (fun t => advance (i t)) := by
  have a := h.asInt
  exact fixed_neutral.fst.pair (fixed_neutral.snd.fst.pair ((Fixed.int 0).pair
    (a.pair ((a.plus a).congr (fun _ => (two_mul _).symm)))))

/-! All three classes are handled explicitly. Comparing two candidates tests their presence and their scalar scores. -/
section
variable {p₁ p₂ : X → Pick} {h g : X → Panel}

theorem fixed_bucket (e : Fixed F x) : Fixed F (fun t => bucket (x t)) := by
  have w := e.snd.fst
  exact (w.eq (.num 0)).by_test (.num 0) ((w.eq (.num 1)).by_test (.num 1) (.num 2))

theorem fixed_take (s : Fixed F i) (e : Fixed F x) :
    Fixed F (fun t => takeAt (i t) (x t)) :=
  ((fixed_bucket e).eq s).pair e

theorem fixed_choose (l : Fixed F p₁) (r : Fixed F p₂) :
    Fixed F (fun t => choose (p₁ t) (p₂ t)) :=
  l.fst.branch (r.fst.branch ((l.snd.snd.snd.le r.snd.snd.snd).by_test r l) l) r

theorem fixed_singleton (e : Fixed F x) : Fixed F (fun t => singleton (x t)) :=
  (fixed_take (.num 0) e).pair ((fixed_take (.num 1) e).pair (fixed_take (.num 2) e))

theorem fixed_join (e : Fixed F h) (l : Fixed F g) :
    Fixed F (fun t => join (h t) (g t)) :=
  (fixed_choose e.fst l.fst).pair ((fixed_choose e.snd.fst l.snd.fst).pair
    (fixed_choose e.snd.snd l.snd.snd))

/-! Compile a lazy change of all three winners. In particular, when old slopes collapse to one, all previous groups are reconsidered explicitly. -/
theorem fixed_transform (e : Fixed F u) (g : Fixed F i) (r : Fixed F p₁) :
    Fixed F (fun t => transform (u t) (i t) (p₁ t)) :=
  r.fst.branch (fixed_take g (fixed_act e r.snd)) ((Fixed.bit false).pair fixed_seed)

theorem fixed_forward (e : Fixed F u) (r : Fixed F h) :
    Fixed F (fun t => forward (u t) (h t)) := by
  have t (i : ℕ) := fixed_choose (fixed_transform e (Fixed.num i) r.fst)
    (fixed_choose (fixed_transform e (Fixed.num i) r.snd.fst)
      (fixed_transform e (Fixed.num i) r.snd.snd))
  exact (t 0).pair ((t 1).pair (t 2))

theorem machine : Seg.Machine F rules :=
  ⟨fixed_neutral,fixed_compose Fixed.left Fixed.right,
    fixed_forward Fixed.left Fixed.right,fixed_join Fixed.left Fixed.right,
    fixed_singleton fixed_seed⟩

end

end

/-! Specialize the range tree to target clocks. A read needs only the depth bound; a range edit consumes the provided width together with its proof of consistency. -/
section
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j h r s t w c l d : ℕ}
variable {x : I → X} {z₁ : X → Tree} {q₁ : X → ℕ × ℕ} {u₁ : X → Tag} {h₁ : X → Panel} {t₁ d₁ j₁ i₁ : X → ℕ} {p₁ b₁ e₁ y₁ : X → ℤ} {f : X → Bool}

theorem fixed_value (s : Fixed F h₁) :
    Fixed F (fun t => value (h₁ t)) :=
  (fixed_choose s.fst (fixed_choose s.snd.fst s.snd.snd)).snd

theorem read_paid (e : Fixed F d₁) (v : Fixed F z₁) (u : Fixed F i₁)
    (r : Fixed F t₁) (w : ∀ i, t₁ (x i) = 2^d₁ (x i))
    (l : ∀ i, (d₁ (x i):ℝ)+1 ≤ T i) :
    Paid F x (fun i => leaf (d₁ (x i)) (z₁ (x i)) (i₁ (x i))) T := by
  have b : Budget T := fun i => (by simp : (1:ℝ) ≤ (d₁ (x i):ℝ)+1).trans (l i)
  have a := machine.read_paid (x:=x) e (.num 0) (.num 0) r u v l
  apply (a.thenFixed (fixed_value Fixed.var) b).congr
  intro i
  rw [w];rfl

theorem change_paid (e : Fixed F d₁) (v : Fixed F z₁) (p : Fixed F q₁) (u : Fixed F u₁)
    (r : Fixed F t₁) (w : ∀ i, t₁ (x i) = 2^d₁ (x i))
    (l : ∀ i, (d₁ (x i):ℝ)+1 ≤ T i) :
    Paid F x (fun i => changeAt (d₁ (x i)) (z₁ (x i)) (q₁ (x i)) (u₁ (x i))) T :=
  machine.edit_paid (.num 0) (.num 0) r p u v e w l

end

/-! One opposite-key insertion or deletion changes one source tournament and one target leaf. Both updates, plus recovery of the current target price, take logarithmic time. -/
section
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j r s t w c l d : ℕ}
variable {x : I → X} {z₁ : X → Tree} {q₁ : X → ℕ × ℕ} {u₁ : X → Tag} {h₁ : X → Panel} {t₁ d₁ j₁ i₁ : X → ℕ} {p₁ b₁ e₁ y₁ : X → ℤ} {f : X → Bool}
variable {f₁ : X → Lane} {m₁ w₁ : X → ℕ} {g₁ : X → Mem ℕ}

theorem replace_paid (e : Fixed F d₁) (v : Fixed F f₁) (u : Fixed F j₁) (g : Fixed F g₁)
    (r : Fixed F t₁) (w : ∀ i, t₁ (x i) = 2^d₁ (x i))
    (l : ∀ i, (d₁ (x i):ℝ)+1 ≤ T i) :
    Paid F x (fun i => replaceAt (d₁ (x i)) (f₁ (x i)) (j₁ (x i)) (g₁ (x i))) T := by
  have b : Budget T := fun i => (by simp : (1:ℝ) ≤ (d₁ (x i):ℝ)+1).trans (l i)
  have a := (g.get (Fixed.num 1)).asInt.minus (((v.snd.get u).get (Fixed.num 1)).asInt)
  exact (change_paid e v.fst (u.pair (u.inc (Fixed.num 1))) (fixed_shift a) r w l).pair
    ((v.snd.put u g).paid x b)

set_option maxHeartbeats 650000 in
theorem put_paid (a : Fixed F m₁) (e : Fixed F d₁) (v : Fixed F f₁) (u : Fixed F j₁)
    (g : Fixed F i₁) (c : Fixed F w₁) (r : Fixed F t₁)
    (w : ∀ i, t₁ (x i) = 2^d₁ (x i)) (l : ∀ i, (d₁ (x i):ℝ)+1 ≤ T i)
    (h : ∀ i, (logFactor (2*m₁ (x i)):ℝ) ≤ T i) :
    Paid F x (fun i => put (m₁ (x i)) (d₁ (x i)) (f₁ (x i)) (j₁ (x i)) (i₁ (x i)) (w₁ (x i))) T := by
  have b : Budget T := fun i => (by simp : (1:ℝ) ≤ (d₁ (x i):ℝ)+1).trans (l i)
  have y := Tournament.paid_edit b (a.paid x b) ((v.snd.get u).paid x b)
    (g.paid x b) (c.paid x b) h
  have p := Fixed.var (F:=F) (X:=X × Mem ℕ)
  apply (Paid.input.pair y).seq
  exact replace_paid (p.fst.seq e) (p.fst.seq v) (p.fst.seq u) p.snd (p.fst.seq r) w l

theorem inspect_paid (e : Fixed F d₁) (v : Fixed F f₁) (u : Fixed F j₁)
    (r : Fixed F t₁) (w : ∀ i, t₁ (x i) = 2^d₁ (x i))
    (l : ∀ i, (d₁ (x i):ℝ)+1 ≤ T i) :
    Paid F x (fun i => inspect (d₁ (x i)) (f₁ (x i)) (j₁ (x i))) T := by
  have b : Budget T := fun i => (by simp : (1:ℝ) ≤ (d₁ (x i):ℝ)+1).trans (l i)
  have y := read_paid e v.fst u r w l
  have p := Fixed.var (F:=F) (X:=Atom × ℕ)
  exact (y.pair (((v.snd.get u).get (Fixed.num 1)).paid x b)).thenFixed
    (p.fst.snd.fst.pair (p.fst.snd.snd.minus p.snd.asInt)) b

end

end NR53.Alarm
