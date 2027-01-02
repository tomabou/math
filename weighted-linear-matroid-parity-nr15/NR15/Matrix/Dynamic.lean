import NR15.Matrix.Menu

/-!
A single program for all shapes. In particular n,m,l, the three exponents
and the scale may all change from one call to another. The finite menu
and the constants depend only on the bound A and the requested slack.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Rect
open NR53 Real
open OAI.LinearAlgebra.MatrixExponent.Rectangle (U)

variable {I : Type*} {F X : Type} [Field F] [DecidableEq F]
  {R n m l : I → ℕ} {T x y z : I → ℝ} {input : I → X}
  {M N : I → Grid F} {A : ℕ} {ε : ℝ}

structure Side (R n : I → ℕ) (x : I → ℝ) (A : ℕ) : Prop where
  pos : ∀ i, 0 ≤ x i
  small : ∀ i, x i ≤ A
  fit : ∀ i, (n i:ℝ) ≤ (R i:ℝ)^(x i)

theorem dynamic (slack : 0 < ε) (pos : ∀ i, 0 < R i)
    (row : Side R n x A) (col : Side R m y A) (inner : Side R l z A)
    (cap : ∀ i, (R i:ℝ)^(U (x i) (y i) (z i) + ε) ≤ T i)
    (log : ∀ i, (logFactor (R i):ℝ) ≤ T i)
    (hR : Paid F input R T) (hn : Paid F input n T) (hl : Paid F input l T)
    (hm : Paid F input m T) (hM : Paid F input M T) (hN : Paid F input N T) :
    Paid F input (fun i => multiply (M i) (N i) (n i) (l i) (m i)) T := by
  obtain ⟨d,hd⟩ := exists_nat_gt (4/ε)
  have hd' : 0 < d := by exact_mod_cast (lt_trans (by positivity) hd : (0:ℝ) < d)
  have wide := (div_lt_iff₀ slack).mp hd
  have budget : Budget T := fun i => le_trans
    (by exact_mod_cast logFactor_pos (R i)) (log i)
  have hu := pay_unit budget hR log d
  let u := fun i => unit d (R i)
  have big : ∀ i, 1 < u i := fun _ => unit_big .. 
  have va := grid_cap hd' pos row.small row.fit
  have vb := grid_cap hd' pos col.small col.fit
  have vc := grid_cap hd' pos inner.small inner.fit
  have a := pay_clog budget hu hn big va
  have b := pay_clog budget hu hm big vb
  have c := pay_clog budget hu hl big vc
  apply by_three budget a b c (fun i => (Nat.clog_le_iff_le_pow (big i)).mpr (va i))
    (fun i => (Nat.clog_le_iff_le_pow (big i)).mpr (vb i))
    (fun i => (Nat.clog_le_iff_le_pow (big i)).mpr (vc i))
  intro j k t
  let S := {i // Nat.clog (u i) (n i) = j ∧ Nat.clog (u i) (m i) = k ∧
    Nat.clog (u i) (l i) = t}
  let f : S → I := Subtype.val
  refine branch (a:=j) (b:=k) (c:=t) hd' (fun i : S => pos (f i))
    (fun i => (Nat.clog_le_iff_le_pow (big (f i))).mp i.property.1.le)
    (fun i => (Nat.clog_le_iff_le_pow (big (f i))).mp i.property.2.1.le)
    (fun i => (Nat.clog_le_iff_le_pow (big (f i))).mp i.property.2.2.le) ?_
    (p:=fun i => U (x (f i)) (y (f i)) (z (f i)) + ε) (fun i => cap (f i))
    (hu.pull f) (hn.pull f) (hl.pull f) (hm.pull f) (hM.pull f) (hN.pull f)
  intro i
  obtain ⟨ej,ek,et⟩ := i.property
  simp only [← ej,← ek,← et]
  have rounded := rounding (i:=(Nat.clog (u (f i)) (n (f i)):ℝ)) (j:=(Nat.clog (u (f i)) (m (f i)):ℝ)) (k:=(Nat.clog (u (f i)) (l (f i)):ℝ)) (d:=(d:ℝ)) (row.pos (f i)) (col.pos (f i)) (inner.pos (f i))
    (by positivity) (by positivity) (by positivity) (by positivity)
    (classify hd' (pos (f i)) (row.pos _) (row.fit _))
    (classify hd' (pos (f i)) (col.pos _) (col.fit _))
    (classify hd' (pos (f i)) (inner.pos _) (inner.fit _))
  change U (Nat.clog (u (f i)) (n (f i))) (Nat.clog (u (f i)) (m (f i)))
    (Nat.clog (u (f i)) (l (f i))) + 1 ≤ _
  unfold u
  linarith only [rounded,wide]

end NR15.Rect
