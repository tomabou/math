import NR53.ReserveSpread
import NR53.AlarmRead

/-! Creating an empty index uses constant defaults. Creating or extending it costs only the length of the inserted batch plus a constant. All probes, including already present pairs, are counted. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j r s t l h : ℕ}
variable {q q' q'' : Index} {a : Shelf} {W : Finset ℕ}
variable {d : Alarm.Record} {u : ℕ → ℕ × ℕ}
variable {x : I → X} {m₁ n₁ j₁ i₁ : X → ℕ} {q₁ : X → Index}
  {d₁ : X → Alarm.Record} {a₁ : X → Shelf} {u₁ : X × ℕ → ℕ × ℕ}

theorem fixed_base : Fixed F (fun _ : X => base) :=
  (((Fixed.num 0).pair (Fixed.num 0).empty).pair (Fixed.bit false).empty).empty

theorem fixed_enter (p : Fixed F a₁) (j : Fixed F j₁) :
    Fixed F (fun x => enter (a₁ x) (j₁ x)) :=
  (p.snd.get j).branch p ((j.pushId p.fst).pair (p.snd.put j (.bit true)))

theorem fixed_one (p : Fixed F q₁) (i : Fixed F i₁) (j : Fixed F j₁) :
    Fixed F (fun x => one (q₁ x) (i₁ x) (j₁ x)) :=
  p.put i (fixed_enter (p.get i) j)

theorem fixed_add (p : Fixed F q₁) (i : Fixed F i₁) (j : Fixed F j₁) :
    Fixed F (fun x => add (q₁ x) (i₁ x) (j₁ x)) :=
  fixed_one (fixed_one p i j) j i

theorem paid_spread (p : Fixed F q₁) (v : Fixed F u₁) (n : Fixed F n₁)
    (e : Budget T) (l : ∀ i, (n₁ (x i) : ℝ) ≤ T i) :
    Paid F x (fun i => spread (q₁ (x i)) (fun j => u₁ (x i,j)) (n₁ (x i))) T := by
  have a := Fixed.var (X:=(X × ℕ) × Index) (F:=F)
  have g := a.fst.seq v
  exact n.payScan p (fixed_add a.snd g.fst g.snd) x e l

theorem paid_seed (m : Fixed F m₁) (d : Fixed F d₁)
    (e : Budget T) (l : ∀ i, ((d₁ (x i)).1 : ℝ) ≤ T i) :
    Paid F x (fun i => seed (m₁ (x i)) (d₁ (x i))) T := by
  have a := Fixed.var (X:=X × ℕ) (F:=F)
  have r := (a.fst.seq d).snd.get a.snd
  have b := Alarm.fixed_row r
  have f := (b.eq (a.fst.seq m)).by_test (.num 0) (b.inc (.num 1))
  exact paid_spread fixed_base (f.pair ((Alarm.fixed_col r).inc (.num 1))) d.fst e l

theorem fixed_count (m : Fixed F m₁) (n : Fixed F n₁) (j : Fixed F j₁) :
    Fixed F (fun i => count (m₁ i) (n₁ i) (j₁ i)) :=
  (j.lt m).by_test (n.inc (.num 1)) (m.inc (.num 1))

theorem paid_fan (m : Fixed F m₁) (n : Fixed F n₁) (j : Fixed F j₁) (p : Fixed F q₁)
    (e : Budget T) (l : ∀ i, (count (m₁ (x i)) (n₁ (x i)) (j₁ (x i)) : ℝ) ≤ T i) :
    Paid F x (fun i => fan (m₁ (x i)) (n₁ (x i)) (j₁ (x i)) (q₁ (x i))) T := by
  have a := Fixed.var (X:=X × ℕ) (F:=F)
  exact paid_spread p (((a.fst.seq j).inc (.num 1)).pair a.snd) (fixed_count m n j) e l

end NR53.Reserve
