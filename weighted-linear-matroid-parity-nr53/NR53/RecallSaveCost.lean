import NR53.RecallSave

/-! Compute the insertion table once, then look up each old cell with its bounded-height directory. All scalar comparisons and writes are charged. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Recall
open Finset Matrix Skew Skew.Hubs Skew.Hubs.Delayed Skew.Hubs.Guide Classical
variable {F X : Type} [Field F] [DecidableEq F] {J : Type*} {T : J → ℝ}
  {n m k i j s t l : ℕ}
open Front
variable {c : X → Config F} {r : X → RankMap} {j₀ i₀ : X → ℕ}
  {x : J → X} {C : J → Config F} {A : J → RankMap}
variable {Z : J → Office F} {P : J → Mem ℕ} {B : J → Mem Label}
  {N : J → ℕ}

theorem paid_answer (c₀ : Paid F x C T) (r₀ : Paid F x A T) (p : Paid F x P T)
    (z : Paid F x Z T) (a : Paid F x B T) (d : Paid F x N T)
    (h : Budget T) (w : ∀ i, ((C i).2.2.2:ℝ) ≤ T i) :
    Paid F x (fun i => (answerAt (C i) (A i) (P i) (Z i) (B i) (N i)).2) T := by
  have g := paid_card z c₀.snd.snd.snd d h w
  have l := c₀.pair (r₀.pair (p.pair (z.fst.snd.fst.pair (a.pair (d.pair g)))))
  exact (l.thenFixed (fixed_resolve Fixed.left Fixed.right.fst Fixed.right.snd.fst
    Fixed.right.snd.snd.fst Fixed.right.snd.snd.snd.fst
    Fixed.right.snd.snd.snd.snd.fst Fixed.right.snd.snd.snd.snd.snd) h).snd

theorem paid_save (c₀ : Paid F x C T) (r₀ : Paid F x A T) (p : Paid F x P T)
    (z : Paid F x Z T) (h : Budget T)
    (e : ∀ i, (tableWork (C i) (A i):ℝ) ≤ T i)
    (w : ∀ i, ((C i).2.2.1:ℝ)*(((C i).2.2.2:ℝ)+1) ≤ T i) :
    Paid F x (fun i => save (C i) (A i) (P i) (Z i)) T := by
  let b := fun i => table (C i) (A i) (C i).2.2.1
  let n := fun i => (C i).2.2.1
  let q := fun i => (((C i).2.2.2:ℝ)+1)
  have v : Budget q := fun _ => by simp [q]
  apply (c₀.pair (r₀.pair (p.pair (z.pair (paid_table c₀ r₀ h e))))).seq
  apply Paid.tabulate (n:=n) (f:=fun i j => (answerAt (C i) (A i) (P i) (Z i) (b i) j).2)
    h v 1 (by simpa using w) Paid.input.fst.snd.snd.fst ((Fixed.num 0).paid _ h)
  have a := Paid.input (F:=F) (a:=fun j : Tick n =>
    ((C j.1,A j.1,P j.1,Z j.1,b j.1),j.2.val)) (T:=fun j => q j.1)
  have l := a.fst.snd.snd
  exact paid_answer a.fst.fst a.fst.snd.fst l.fst l.snd.fst l.snd.snd a.snd (fun j => v j.1)
    (fun _ => le_add_of_nonneg_right zero_le_one)

end NR53.Reserve.Recall
