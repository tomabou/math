import NR15.Flag.CacheReady

/-! Batched LF9 for indexed source access. The same charge
accounts for table preparation, support lists, and the product. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Assembly.Cache
open NR53 Finset Numerical
variable {F X : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T U : ι → ℝ} {m n i j k l : ℕ}
    {x : Frame F} {b : Task F} {y : X}
    (f : (X × ℕ) × ℕ → F)

variable (h : Fixed F f)
  {δ : ℝ} {M r : ℕ} {S : Finset Cell} {A B : ℕ → ℕ} {p : Cell → ℕ}

abbrev Requests (F X : Type) := ℕ × Mem (Task F × X)

def layout (z : Requests F X) : Jobs F := (z.1,fun i => (z.2 i).1)

def answer (z : Requests F X) :=
  tab (fun _ _ => (0:F)) z.1 (fun i => run (ready f (z.2 i).1 (z.2 i).2))

theorem correct {z : Requests F X} (s : Schedule (layout z) n M r S A B p)
    (v : i < z.1) (u : j < rows (z.2 i).1.1) (w : k < cols (z.2 i).1.1) :
    answer f z i j k =
      ∑ l ∈ range (stages (z.2 i).1.1), (if ((z.2 i).1.1.2.1 j l).1 then
        ((z.2 i).1.1.2.1 j l).2.2 * f (((z.2 i).2,((z.2 i).1.1.2.1 j l).2.1),k)
        else 0) := by
  rw [answer,tab_in _ _ v]
  exact ((install_plan (g:=source f (z.2 i).1 (z.2 i).2) (s.plan v)).correct u w).trans
    (applies_eq f (s.plan v).legal u w)

include h in
theorem paid_answer (d : 0 < δ) (z : ι → Requests F X) (n M r : ι → ℕ)
    (S : ι → Finset Cell) (A B : ι → ℕ → ℕ) (p : ι → Cell → ℕ)
    (s : ∀ j, Schedule (layout (z j)) (n j) (M j) (r j) (S j) (A j) (B j) (p j)) :
    Paid F z (fun j => answer f (z j))
      (fun j => total δ (n j) (M j) (r j) (S j) (A j) (B j) (p j)) := by
  let T := fun j => total δ (n j) (M j) (r j) (S j) (A j) (B j) (p j)
  let m := fun j => (z j).1
  let U := fun j i => fee δ ((z j).2 i).1 (n j) (count (S j) i) (8*visits (S j) (p j) i)
  have ht : Budget T := fun _ => le_add_of_nonneg_right (by positivity)
  have hu : ∀ j i, i < m j → 1 ≤ U j i :=
    fun j i h => ((s j).plan h).budget δ
  refine Paid.sumTab (n:=m) (U:=U) (f:=fun j i => run (ready f ((z j).2 i).1 ((z j).2 i).2)) ht hu
    1 (fun j => by rw [Nat.cast_one,one_mul]; exact (s j).sum d.le)
    (Fixed.var.fst.paid z ht) ((Fixed.lit 0).empty.empty.paid z ht) ?_
  let v := fun j : Tick m => (z j.1,j.2.val)
  have a := Fixed.var (F:=F) (X:=Requests F X × ℕ)
  have b : Budget (fun j : Tick m => U j.1 j.2.val) :=
    fun j => hu j.1 j.2.val j.2.isLt
  have z₀ := (a.fst.snd.get a.snd).paid v b
  let g := fun j : Tick m => (z j.1).2 j.2.val
  let w := fun j : Tick m => n j.1
  let c := fun j : Tick m => count (S j.1) j.2.val
  let q := fun j : Tick m => 8 * visits (S j.1) (p j.1) j.2.val
  have ok : ∀ i, Plan (g i).1 (w i) (c i) (q i) :=
    fun i => (s i.1).plan i.2.isLt
  exact (z₀.seq (paid_ready f h d g w c q ok)).seq
    (paid_run d (fun i => ready f (g i).1 (g i).2) w c q (fun i => install_plan (ok i)))

end NR15.Flag.Assembly.Cache
