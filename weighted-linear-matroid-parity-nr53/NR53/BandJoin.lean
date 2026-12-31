import NR53.BandService

/-! Charge the entire capped phase after loading the adjacent panels.
The archive contains at most 4r individual incidences. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ladder.Bands
variable {F : Type} [Field F] [DecidableEq F] {K : Type*} {U : K → ℝ}
open Ordinary
variable {r n a b : ℕ}

section

def price (δ : ℝ) (u : Request F) :=
  (u.2.1.2:ℝ)*(u.1.1.1:ℝ)^(1+δ)*((u.1.1.1+2*u.1.1.2:ℕ):ℝ)

variable {δ : ℝ} {u : Request F}

theorem Fits.bound (h : Fits u) (z : 0 < δ) :
    let w := restore u (run (issue u))
    1 ≤ price δ u ∧
    (batchSize w.2:ℝ)*((batchSize w.2:ℝ)+1) ≤ 20*price δ u ∧
    (w.1.1.2:ℝ)*((batchSize w.2:ℝ)+1) ≤ 20*price δ u ∧
    (w.1.1.1:ℝ)*((w.2.2.1.1:ℝ)+1) ≤ 20*price δ u := by
  intro w
  let r : ℝ := u.1.1.1
  let n : ℝ := u.1.1.2
  have R : 1 ≤ r := by unfold r;exact_mod_cast h.size.1
  have N : 0 ≤ n := by unfold n;positivity
  have B : 1 ≤ (u.2.1.2:ℝ) := by exact_mod_cast h.pos
  have sr : r ≤ r^(1+δ) := Real.self_le_rpow_of_one_le R (by linarith)
  have C : r*(r+2*n) ≤ price δ u := by
    unfold price
    push_cast
    exact mul_le_mul_of_nonneg_right
      (sr.trans (le_mul_of_one_le_left (zero_le_one.trans (R.trans sr)) B)) (by positivity)
  have L : (batchSize w.2:ℝ) ≤ 4*r := by unfold r;exact_mod_cast h.size.2.1
  have M : (w.2.2.1.1:ℝ) ≤ r := Nat.cast_le.mpr h.size.2.2
  have U := mul_le_mul L (show (batchSize w.2:ℝ)+1 ≤ 5*r by linarith)
    (by positivity) (by positivity)
  have V := mul_le_mul_of_nonneg_left (show (batchSize w.2:ℝ)+1 ≤ 5*r by linarith) N
  change _ ∧ _ ∧ n * _ ≤ _ ∧ r * _ ≤ _
  have W := mul_le_mul_of_nonneg_left (show (w.2.2.1.1:ℝ)+1 ≤ 2*r by linarith)
    (zero_le_one.trans R)
  have E := mul_nonneg (zero_le_one.trans R) N
  exact ⟨(one_le_mul_of_one_le_of_one_le R (by linarith)).trans C,by linarith,
    by nlinarith,by nlinarith⟩

theorem paid_solve (z : 0 < δ) (u : K → Request F) (ok : ∀ i, Fits (u i)) :
    Paid F u (fun i => solve (u i)) (fun i => price δ (u i)) := by
  let T := fun i => price δ (u i)
  have h := fun i => (ok i).bound z
  have hT : Budget T := fun i => (h i).1
  have g : Paid F u (fun i => run (issue (u i))) T :=
    (fixed_issue.paid u hT).seq
      (sized_run z (fun i => issue (u i)) (fun i => (u i).1.1.1)
        (fun i => (u i).1.1.1+2*(u i).1.1.2) (fun i => (ok i).sized))
  have v := (Paid.input.pair g).thenFixed fixed_restore hT
  apply v.seq
  have p := paid_unpack (F := F) (U := fun i => 20*T i)
    (fun i => restore (u i) (run (issue (u i))))
    (fun i => one_le_mul_of_one_le_of_one_le (by norm_num) (hT i))
    (fun i => (h i).2.1) (fun i => (h i).2.2.1) (fun i => (h i).2.2.2)
  exact p.grow 20 (fun i => by norm_num)

end

/-! The only remaining input to this implementation of the higher
odd-length branch is the method of filling in the static panels. -/
section
open Route

structure Builder (F : Type) [Field F] [DecidableEq F] where
  make : Ordinary.State F → ℕ → Feed F
  ok : ∀ z d, Tall z d → Flexible z d (make z d)

def Builder.higher (p : Builder F) : Higher F :=
  ⟨fun z d => solve (ask z d (p.make z d)),fun z d h => (p.ok z d h.tall _ h.room).result⟩

def input (i : Tower F) := (entry i.val.1,i.val.2)

def charge (δ : ℝ) (i : Tower F) :=
  (i.width:ℝ)*oneRate (2+δ) i.val.1.1

def Builder.Fast (p : Builder F) (δ : ℝ) :=
  Paid F input (fun i => p.make i.val.1 i.val.2) (charge δ)

variable {δ : ℝ} {p : Builder F}

theorem budget (hδ : 0 < δ) (i : Tower F) :
    1 ≤ charge δ i ∧ (i.val.1.1.rows:ℝ) ≤ charge δ i := by
  have a : 1 ≤ (i.val.1.1.rows:ℝ) := by exact_mod_cast i.property.pos
  have c := unit_charged F hδ
  have v := (Greedy.rate_at_least (x := i.val.1.1) i.property.pos c.power).trans
    (c.cover _ i.property.pos)
  have w : (i.val.1.1.rows:ℝ) ≤ charge δ i := v.trans
    (le_mul_of_one_le_left (zero_le_one.trans (a.trans v)) (by exact_mod_cast i.room.pos))
  exact ⟨a.trans w,w⟩

def Builder.runAt (p : Builder F) (z : Ordinary.State F) (d b : ℕ) :=
  solve (askAt z d b (p.make z d))

theorem Builder.Fast.paid (m : p.Fast δ) (hδ : 0 < δ) :
    Paid F (fun i : Tower F => (input i,i.width))
      (fun i => p.runAt i.val.1 i.val.2 i.width) (charge δ) := by
  let x := fun i : Tower F => askAt i.val.1 i.val.2 i.width (p.make i.val.1 i.val.2)
  have h : Budget (charge δ (F := F)) := fun i => (budget hδ i).1
  let a := fun i : Tower F => (input i,i.width)
  have w := Paid.input (F := F) (a := a) (T := charge δ)
  have z := w.fst.fst.fst
  have d := w.fst.snd.thenFixed (Fixed.var.quot (.num 2)) h
  have front : Paid F a x (charge δ) :=
    (z.fst.fst.pair z.snd).pair ((d.pair w.snd).pair (w.fst.seq m))
  have tail := paid_solve hδ x (fun i => (p.ok _ _ i.property _ i.room).fits)
  apply front.seq
  apply tail.mono
  intro i
  change (i.width:ℝ)*(i.val.1.1.rows:ℝ)^(1+δ)*(spanSize i.val.1.1:ℝ) ≤ _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ ((unit_charged F hδ).cover _ i.property.pos)
  unfold Greedy.rate wideTime
  rw [show (2:ℝ)+δ-1 = 1+δ by ring]

theorem Builder.Fast.fits (m : p.Fast δ) (hδ : 0 < δ) :
    p.higher.Fits (2+δ) := by
  let a := fun i : DeepCase F => input (ascend i)
  let T := fun i : DeepCase F => charge δ (ascend i)
  have h : Budget T := fun i => (budget hδ (ascend i)).1
  have w := Paid.input (F := F) (a := a) (T := T)
  have count := w.fst.fst.fst.fst.fst.seq
    (paid_cubefloor F _ h (fun i => (budget hδ (ascend i)).2))
  have b := (count.pair w.snd).thenFixed (Route.fixed_size Fixed.left Fixed.right) h
  exact (w.pair b).seq ((m.paid hδ).pull ascend)

theorem Builder.Fast.menu (m : p.Fast δ) (hδ : 0 < δ) :
    MenuCost (2+δ) (oneRate (2+δ)) (HI.first F) p.higher.install :=
  (m.fits hδ).menu hδ

end

end NR53.Ladder.Bands
