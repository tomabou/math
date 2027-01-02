import NR53.GatePaintStart

/-! Old candidates leave the pair of indices unchanged. Full registration is charged only for newly admitted axes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.OrderTree.Log
open Finset PriorityTree
variable {H n j a k r b i : ℕ} {S : Finset ℕ}
  {A B K : Finset (Fin n)} {t : Book} {ρ : Fin n → ℕ} {σ : Fin n → Bool}
  {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}
  {M : Board} {q : Reserve.Index}
variable {p₁ : X → Printer F} {i₁ j₁ k₁ : X → ℕ} {m₁ : X → Board}
  {u₁ : X × ℕ → ℕ × ℕ} {x : I → X} {T : I → ℝ} {o₁ : X → Ids} {d₁ : X → Alarm.Record}
variable {q₁ : X → Reserve.Index}

def admitBoard (p : Printer F) (M : Board) (i : ℕ) :=
  if Reserve.oldAt p.2.1 i then M else extendAt p M i

def admitMarks (z : Extra F) : Marks :=
  (Reserve.allowEntry z.1.2 z.2.1.1 z.2.2,admitBoard z.1 z.2.1.2 z.2.2)

def admitCost (z : Extra F) := paintCost z.1 (Reserve.amount z.1.2 z.2.2)

theorem paid_admitBoard (p : Fixed F p₁) (m : Fixed F m₁) (i : Fixed F i₁)
    (h : Budget T) (l : ∀ j, (paintCost (p₁ (x j)) (Reserve.amount (p₁ (x j)).2 (i₁ (x j))):ℝ) ≤ T j) :
    Paid F x (fun j => admitBoard (p₁ (x j)) (m₁ (x j)) (i₁ (x j))) T := by
  apply Paid.split h ((Reserve.fixed_oldAt p.snd.fst i).paid x h)
  · exact (m.paid (fun j : {j // Reserve.oldAt (p₁ (x j)).2.1 (i₁ (x j)) = true} => x j)
      (T:=fun j => T j.val) (fun j => h j.val)).congr fun j =>
      (ite_eq_left j.property).symm
  · have v := paid_extendAt p m i
      (fun j : {j // Reserve.oldAt (p₁ (x j)).2.1 (i₁ (x j)) ≠ true} => x j)
    have r := v.mono (U:=fun j => T j.val) fun j => by
      simpa only [Reserve.amount,ite_eq_right j.property] using l j.val
    exact r.congr fun j => (ite_eq_right j.property).symm

theorem paintCost_le (p : Printer F) (n : ℕ) :
    (n:ℝ) ≤ (paintCost p n:ℝ) := by
  exact Nat.cast_le.mpr ((Nat.le_succ n).trans (Nat.le_mul_of_pos_right (n+1)
    (show 0 < access p.1.1 by unfold access;omega)))

attribute [local irreducible] Reserve.amount Reserve.allowEntry admitBoard paintCost

theorem paid_admitMarks (F : Type) [Field F] [DecidableEq F] :
    Paid F id (admitMarks (F:=F)) (fun z => (admitCost z:ℝ)) := by
  let U := fun z : Extra F => (admitCost z:ℝ)
  have v := Fixed.var (F:=F) (X:=Extra F)
  have b : Budget U := paint_budget (fun z : Extra F => z.1) (fun z => Reserve.amount z.1.2 z.2.2)
  have l (z : Extra F) : (Reserve.amount z.1.2 z.2.2:ℝ) ≤ U z :=
    paintCost_le z.1 (Reserve.amount z.1.2 z.2.2)
  unfold admitMarks
  exact (Reserve.paid_admit (x:=id) v.fst.snd v.snd.fst.fst v.snd.snd b l).pair
    (paid_admitBoard (x:=id) v.fst v.snd.fst.snd v.snd.snd b (fun _ => le_rfl))

end NR53.OrderTree.Log
