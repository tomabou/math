import NR53.Menu

/-! A miss, one cheap greedy block, a single long exchange, or a
short equal-length block. Only the selected branch will be run. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary
open Finset Elim
variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p} {B J K R : Selection p}
  {S T U : Selection r} {q t d L P : ℕ}
namespace Route
variable {x : Input F} {u v : Answer} {a : State F} {y : ℕ × Answer}
open Len
variable [DecidableEq F] {s : ℝ} {W : Input F → ℝ} {g : First F} {k : Group F}
  {I : Type*} {Z : I → ℝ}

def dispatch (k : Group F) (a : State F) (y : ℕ × Answer) : Fragment :=
  if a.1.rows < y.1 then (0,0,a.2) else
    (y.1, if y.1 = 1 then ones a else
      if 2 ≤ scale a y.1 then k.run a y.1 else (1,y.2))

def menu (g : First F) (k : Group F) : Service F where
  capacity := cubefloor
  pos := cubic_pos
  run a := dispatch k a (g.run a)
  gives x u p v := by
    have t := g.ok (x,u) v p
    unfold dispatch
    split
    · exact Or.inl ⟨rfl,rfl,t.complete v le_rfl ‹_›⟩
    · rename_i l
      have h := le_of_not_gt l
      split
      · exact one v p t h ‹_›
      · split
        · exact many (k.ok _ _ (ready v p t h ‹_› ‹_›))
        · exact solo v t h ‹_›

abbrev SmallCase (F : Type) [Field F] := {i : State F × ℕ // Short i.1 i.2}

structure MenuCost (s : ℝ) (W : Input F → ℝ) (g : First F) (k : Group F) : Prop where
  square : ProductSpec F (s+1/4) (fun n b => b ≤ n)
  thin : ProductSpec F s Thin
  power : 2 ≤ s
  cover : ∀ x : Input F, 0 < x.rows → Greedy.rate s x ≤ W x
  search : Paid F (fun i : Entry F => entry i.val) (fun i => g.run i.val) (fun i => W i.val.1)
  batch : Paid F (fun i : SmallCase F => (entry i.val.1,i.val.2))
    (fun i => k.run i.val.1 i.val.2)
    (fun i => (scale i.val.1 i.val.2:ℝ)*W i.val.1.1)

theorem fixed_size {X : Type} {d p : X → ℕ} (u : Fixed F p) (v : Fixed F d) :
    Fixed F fun x => size (p x) (d x) := by
  have q := u.quot v
  apply (Fixed.by_test (q.lt (.num 1)) (.num 1) q).congr
  intro x
  unfold size
  split <;> omega

namespace MenuCost
variable (m : MenuCost s W g k)
include m

theorem rows (p : 0 < a.1.rows) : (a.1.rows:ℝ) ≤ W a.1 :=
  (Greedy.rate_at_least p m.power).trans (m.cover _ p)

theorem budget (a : State F) (p : 0 < a.1.rows) : 1 ≤ W a.1 :=
  (show (1:ℝ) ≤ a.1.rows by exact_mod_cast p).trans (m.rows (a := a) p)

theorem paid_ones (a : I → State F) (v : ∀ i, Valid (a i)) (p : ∀ i, 0 < (a i).1.rows)
    (le : ∀ i, (cubefloor (a i).1.rows:ℝ)*W (a i).1 ≤ Z i) :
    Paid F (fun i => entry (a i)) (fun i => ones (a i)) Z := by
  let r := fun i => (a i).1.rows
  let z := fun i => cubefloor (r i)
  have t (i : I) : W (a i).1 ≤ Z i :=
    (le_mul_of_one_le_left (zero_le_one.trans (m.budget _ (p i)))
      (show 1 ≤ (z i:ℝ) by exact_mod_cast cubic_pos (p i))).trans (le i)
  have h : Budget Z := fun i => (m.budget _ (p i)).trans (t i)
  have l := fun i => (m.rows (a := a i) (p i)).trans (t i)
  have raw := Paid.input (F := F) (a := fun i => entry (a i)) (T := Z)
  have c := raw.fst.fst.fst.fst.seq (paid_cubefloor F r h l)
  have w := Fixed.var (F := F) (X := ℕ)
  have e := (c.thenFixed (w.times w) h).congr (f := fun i => z i ^ 2)
    (fun i => (pow_two _).symm)
  apply (raw.fst.fst.pair (raw.fst.snd.pair (raw.snd.pair (c.pair e)))).seq
  apply (Greedy.paid_pass m.square m.thin m.power (fun i => (a i).1)
    (fun i => (a i).2) z (fun i => z i ^ 2) p (fun i => cubic_pos (p i))
    (fun _ => cubic_sq _) v (fun _ => le_rfl)).mono
  exact fun i => (mul_le_mul_of_nonneg_left (m.cover _ (p i)) (Nat.cast_nonneg _)).trans (le i)

end MenuCost
end Route
end NR53.Ordinary
