import NR15.Flag.Span

/-! The dynamic rectangular exponent applies to square output tiles
independently of the number of physical columns. Reuse the exact
NR53 strip layout and assembly of a horizontal product. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Panel
open NR53
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}

abbrev Tile (F : Type) := (Job F × ℕ) × ℕ

theorem paid_tile (a : 0 < δ) (B : I → Job F) (h s l : I → ℕ)
    (size : ∀ i, (B i).1.1 = h i*h i) (v : ∀ i, Limits (h i) (B i).1.2 (s i)) :
    Paid F (fun i => ((B i,l i),h i)) (fun i => productTile (B i) (l i))
      (fun i => fee δ (h i) (s i) (h i*h i)) := by
  let t := fun i => fee δ (h i) (s i) (h i*h i)
  let x : I → Tile F := fun i => ((B i,l i),h i)
  have p : Budget t := fun i =>
    (Nat.one_le_cast.mpr (logFactor_pos (h i))).trans ((v i).logs a.le)
  have u := Fixed.var (F:=F) (X:=Tile F)
  have w := Fixed.var (F:=F) (X:=(Tile F × ℕ) × ℕ)
  have g := w.fst.fst.fst
  have cell := (g.fst.snd.snd.get w.fst.snd).get (w.snd.inc (g.fst.fst.fst.times g.snd))
  have b := u.fst.fst.fst
  have copy := Fixed.payRect b.snd b.fst cell x p (by
    intro i
    have r : 0 < (B i).1.1 := (size i).symm ▸ Nat.mul_pos (v i).pos (v i).pos
    have f : (B i).1.2 ≤ (B i).1.1 := (v i).inner.trans_eq (size i).symm
    exact box_le r r f le_rfl (by rw [size]; exact (v i).area a.le _))
  have o : Rect.Side h (fun i => (B i).1.1) (fun _ => 2) 2 := by
    refine ⟨fun _ => by norm_num,fun _ => by norm_num,fun i => ?_⟩
    rw [size,Real.rpow_two,pow_two,Nat.cast_mul]
  have c : Rect.Side h (fun i => (B i).1.2) (fun i => width (h i) (B i).1.2) 2 :=
    ⟨fun i => zero_le_one.trans (v i).low,fun i => by simpa using (v i).upper,
      fun i => (Nat.cast_le.mpr (le_max_right _ _)).trans_eq (v i).raised.symm⟩
  have input := u.paid x p
  have d := input.fst.fst.fst
  have r := Rect.dynamic a (fun i => (v i).pos) o o c (fun i => (v i).rectangle δ)
    (fun i => (v i).logs a.le) input.snd d.fst d.snd d.fst input.fst.fst.snd.fst copy
  apply r.congr
  intro i
  apply rectangle_congr
  intro j k hj hk
  exact strip_law (B i) (l i) j k hk

theorem parts {h k n s : ℕ} (_v : Limits h k s) (l : h*h ≤ n) (δ : ℝ) :
    ((n/(h*h)+1:ℕ):ℝ)*fee δ h s (h*h) ≤ 2*fee δ h s n := by
  have a : (n/(h*h)+1)*(h*h) ≤ 2*n := by
    have := Nat.div_mul_le_self n (h*h)
    rw [add_mul,one_mul]
    omega
  have b : ((n/(h*h)+1:ℕ):ℝ)*(h*h:ℕ) ≤ 2*(n:ℝ) := by exact_mod_cast a
  unfold fee
  calc
    _ = ((n/(h*h)+1:ℕ):ℝ)*(h*h:ℕ)*((h:ℝ)*s*h^δ) := by ring
    _ ≤ 2*n*((h:ℝ)*s*h^δ) := mul_le_mul_of_nonneg_right b (by positivity)
    _ = _ := by ring


theorem paid_wide (a : 0 < δ) (B : I → Job F) (h s n : I → ℕ)
    (size : ∀ i, (B i).1.1 = h i*h i) (v : ∀ i, Limits (h i) (B i).1.2 (s i))
    (flat : ∀ i, h i*h i ≤ n i) :
    Paid F (fun i => ((B i,n i),h i)) (fun i => wide (B i) (n i))
      (fun i => fee δ (h i) (s i) (n i)) := by
  let x : I → Tile F := fun i => ((B i,n i),h i)
  let t := fun i => fee δ (h i) (s i) (n i)
  let u := fun i => fee δ (h i) (s i) (h i*h i)
  let p := fun i => n i/(B i).1.1 + 1
  have m (i) : 0 < (B i).1.1 := by rw [size]; exact Nat.mul_pos (v i).pos (v i).pos
  have l (i) : 0 < n i := (m i).trans_le ((size i).le.trans (flat i))
  have c (i) : ((B i).1.1:ℝ)*n i ≤ t i := by rw [size]; exact (v i).area a.le (n i)
  have bt : Budget t := fun i => (one_le_mul_of_one_le_of_one_le
    (Nat.one_le_cast.mpr (m i)) (Nat.one_le_cast.mpr (l i))).trans (c i)
  have bu : Budget u := fun i =>
    (Nat.one_le_cast.mpr (logFactor_pos (h i))).trans ((v i).logs a.le)
  have z := Fixed.var (F:=F) (X:=Tile F)
  have count := ((z.fst.snd.quot z.fst.fst.fst.fst).inc (.num 1)).paid x bt
  have all : Paid F x (fun i => tiles (B i) (n i)) t := by
    apply Paid.tabulate (n:=p) (f:=fun i => productTile (B i)) bt bu 2 _
      count ((Fixed.lit 0).empty.empty.paid x bt)
    · have g := paid_tile a (fun j : Tick p => B j.1) (fun j => h j.1)
        (fun j => s j.1) (fun j => j.2.val) (fun j => size _) (fun j => v _)
      have d := Fixed.var (F:=F) (X:=Tile F × ℕ)
      exact (((d.fst.fst.fst.pair d.snd).pair d.fst.snd).paid _ (fun j : Tick p => bu j.1)).seq g
    · intro i
      unfold p
      rw [size]
      exact parts (v i) (flat i) δ
  have src := z.paid x bt
  have arg := (src.fst.fst.fst.fst.pair src.fst.snd).pair all
  have f := Fixed.var (F:=F) (X:=(ℕ × ℕ) × Mem (Grid F))
  have r := Fixed.var (F:=F) (X:=(((ℕ × ℕ) × Mem (Grid F)) × ℕ) × ℕ)
  have header := r.fst.fst.fst.fst
  have cell := ((r.fst.fst.snd.get (r.snd.quot header)).get r.fst.snd).get (r.snd.rem header)
  exact (arg.seq (Fixed.payRect f.fst.fst f.fst.snd cell _ bt
    (fun i => box_le (m i) (l i) le_rfl le_rfl (c i)))).congr (fun i => tiles_eq _ _ (m i))

end NR15.Flag.Panel

