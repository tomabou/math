import NR15.Islet.Sound

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Islet

open NR53 NR53.Front NR15.Scan
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {i j k l n m h b p q u v : ℕ} {a d : Desk F} {x : Front.Data F}
  {z : Front.Job F} {f : Mem Bool} {σ : Mem ℕ}


def names (x : Front.Data F) (f : Mem Bool) (h : ℕ) :=
  tab 0 x.1.1 fun j => if f j then x.2.1 j else h

def cut (x : Front.Data F) (f : Mem Bool) (h : ℕ) : Front.Data F :=
  (x.1,names x f h,x.2.2)

theorem names_same (s : live x f i) (h : ℕ) : names x f h i = x.2.1 i := by
  simp [names,tab,s.1,s.2]

theorem names_out (p : i < x.1.1) (q : f i = false) (h : ℕ) : names x f h i = h := by
  simp [names,tab,p,q]

def guard (x : Front.Data F) (f : Mem Bool) (h : ℕ) : Desk F :=
  (tab (false,0,0) x.1.1 (fun i => (!f i,0,0)),
    tab 0 x.1.1 (fun i => if f i then (setup x).2.1 i else 0),
    (setup (cut x f h)).2.2)

structure Copy (x : Front.Data F) (f : Mem Bool) (a d : Desk F) : Prop where
  ready : Valid x f a
  entries : ∀ i, live x f i → d.1 i = a.1 i
  dormant : ∀ i < x.1.1, f i = false → d.1 i = (true,0,0)
  pointers : ∀ i, live x f i → d.2.1 i = a.2.1 i
  groups : ∀ i, live x f i → d.2.2 i = a.2.2 i

theorem buckets {u v : ℕ → ℕ} {r s : ℕ → Bool}
    (t : ∀ i < k, r i = s i) (w : ∀ i < k, r i → u i = v i) :
    bucket u r k = bucket v s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have p := ih (fun i h => t i (by omega)) (fun i h => w i (by omega))
    change (if r k then store (bucket u r k) (u k) (k+1) else _) =
      (if s k then store (bucket v s k) (v k) (k+1) else _)
    rw [← t k (Nat.lt_succ_self _)]
    split
    next a => rw [w _ (Nat.lt_succ_self _) a,p]
    exact p

theorem Closed.seed (g : Closed x f) (h : ℕ) : Copy x f (setup x) (guard x f h) := by
  refine ⟨g.start,?_,?_,?_,?_⟩
  · intro i q
    simp [guard,setup,tab,q.1,q.2]
  · intro i q u
    simp [guard,tab,q,u]
  · intro i q
    simp [guard,tab,q.1,q.2]
  intro i q
  let c := fun j => !(decide (x.2.2.2 j = 0))
  have y : bucket (names x f h) c x.1.1 = bucket x.2.1 c x.1.1 := by
    apply buckets (fun _ _ => rfl)
    intro j p t
    apply names_same
    by_contra a
    simp [c,g.src j p (silent p a)] at t
  simp only [guard,setup,cut,tab_in _ _ q.1,names_same q h]
  exact congrArg (fun v => light x v 1 (0,0,0) (x.2.1 i) (zeroCard (x.2.1 i))) y


end NR15.Islet
