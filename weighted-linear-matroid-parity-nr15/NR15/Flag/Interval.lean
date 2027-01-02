import NR53.WindowProgram
import NR15.Flag.Dimensions

/-!
LF8 executable for supports which are intervals in a known (priority
or price) order. They need not form a nested family. We generate the
identity order of the supplied axes and use the actual NR53 products
and active-list code. See also NR53.WindowCount and NR53.WindowProgram.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Interval
open Finset NR53 NR53.Nested
open NR53.Windows hiding Fit volume correct paid_run layers_paid run

variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
variable {n k h t w i j c : ℕ} {R : Mem (Mem Bool)} {a : Order}
variable {x : Batch F} {δ : ℝ}

theorem windows (v : Valid n a) (e : ∀ i < k, Lined n a (R i))
    (q : Sparse n k w R) (p : 0 < h) (t : ℕ) :
    h * (∑ l ∈ range t, (active n h k a R l).1) ≤ 2*k*h + n*w := by
  let S : Mem (Mem Bool) := fun i => meets n h a (R i)
  have b : (∑ l ∈ range t, (active n h k a R l).1) =
      ∑ i ∈ range k, #(group t (S i)) := by
    rw [switch]
    exact sum_congr rfl (fun l _ => list_card (active_list ..))
  rw [b,mul_sum]
  refine (sum_le_sum (fun i r => hits_le v (e i (mem_range.mp r)) p t)).trans ?_
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul]
  exact add_le_add (by apply le_of_eq; ring) q.total

def axes (x : Batch F) := initial (rows x)
def base (x : Batch F) := (x,axes x)
def run (x : Batch F) := collect x (axes x) (layers x (axes x))
def volume (x : Batch F) (l : ℕ) := height x + step x*(live x (axes x) l).1

structure Supported (x : Batch F) : Prop where
  support : ∀ i < rows x, ∀ j < rank x, x.2.2.1 i j ≠ 0 → x.2.1 j i = true
  interval : ∀ j < rank x, ∀ i < rows x, ∀ k < rows x, ∀ l < rows x,
    x.2.1 j i → x.2.1 j k → i ≤ l → l ≤ k → x.2.1 j l

structure Fit (x : Batch F) (c : ℕ) : Prop extends Sized x, Supported x where
  sparse : Sparse (rows x) (rank x) (c*step x) x.2.1

theorem Supported.lined (d : Supported x) : ∀ i < rank x, Lined (rows x) (axes x) (x.2.1 i) := by
  intro i hi j hj k hk l hl a b u v
  simp [axes,initial,hj,hk,hl] at u v
  exact d.interval i hi j hj k hk l hl a b u v

theorem Fit.inner (d : Fit x c) :
    step x*(∑ l ∈ range (count x), (live x (axes x) l).1) ≤
      2*rank x*step x + rows x*c := by
  apply Nat.le_of_mul_le_mul_left _ d.pos
  have h := windows (Valid.initial (rows x)) d.lined d.sparse d.positive (count x)
  unfold live axes
  rw [← mul_assoc]
  exact h.trans (by unfold height; apply le_of_eq; ring)

theorem Fit.combined (d : Fit x c) :
    ∑ l ∈ range (count x), volume x l ≤ allowance x c := by
  simp only [volume,sum_add_distrib,← mul_sum,sum_const,card_range,smul_eq_mul]
  exact (add_le_add d.windows d.inner).trans (by unfold allowance; apply le_of_eq; ring)

theorem Fit.cost (d : Fit x c) (δ : ℝ) :
    ∑ l ∈ range (count x), price δ ((x,axes x),l) ≤ time δ x c := by
  have e (l : ℕ) : price δ ((x,axes x),l) = factor δ x * (volume x l:ℝ) := by
    dsimp only [price,bill,names,volume]; push_cast; rfl
  simp only [e,← mul_sum,time]
  apply mul_le_mul_of_nonneg_left _ (by unfold factor; positivity)
  exact_mod_cast d.combined

theorem layers_paid (P : ProductSpec F (2+δ) Thin) (q : 0 ≤ δ)
    (x : I → Batch F) (c : I → ℕ) (d : ∀ i, Fit (x i) (c i)) :
    Paid F (fun i => base (x i)) (fun i => layers (x i) (axes (x i)))
      (fun i => time δ (x i) (c i)) := by
  let u := fun i => base (x i)
  let k := fun i => count (x i)
  let U := fun i l => price δ (u i,l)
  have v : Budget (fun i => time δ (x i) (c i)) := fun i => (d i).one q _
  have w := (Fixed.var (F:=F) (X:=Batch F × Order)).fst.fst
  have s := w.snd.fst
  have e := ((w.fst.fst.quot (s.times s)).inc (.num 1)).paid u v
  refine Paid.sumTab (n:=k) (U:=U)
    (f:=fun i l => single (x i) (axes (x i)) l) v (fun i l _ => ((d i).base q _).1)
    1 (fun i => by rw [Nat.cast_one,one_mul]; exact (d i).cost δ)
    e ((Fixed.lit 0).empty.empty.paid u v) ?_
  exact single_paid P q (fun i : Tick k => (u i.1,i.2.val)) (fun i => (d i.1).toSized)

theorem correct (m : Sized x) (q : Supported x) (e : i < rows x) (g : j < cols x) :
    run x i j = dot x.2.2.1 x.2.2.2 (rank x) i j := by
  have v : Valid (rows x) (axes x) := Valid.initial _
  have l : (axes x).1 i / height x < count x :=
    Nat.lt_succ_of_le (Nat.div_le_div_right (v.place _ e).le)
  dsimp only [run,collect,layers]
  rw [rectangle_in _ e g,tab_in _ _ l,single_in m v e g]
  exact list_all (active_list _ _ _ _ _ _)
    (fun k => x.2.2.1 i k * x.2.2.2 k j) (fun k b u =>
      present v e m.positive (q.support i e k b (left_ne_zero_of_mul u)))

theorem paid_run (q : 0 < δ) (x : I → Batch F) (c : I → ℕ)
    (d : ∀ i, Fit (x i) (c i)) :
    Paid F x (fun i => run (x i)) (fun i => time δ (x i) (c i)) := by
  let T := fun i => time δ (x i) (c i)
  have v : Budget T := fun i => (d i).one q.le _
  have a := init_paid rows (Fixed.var (F:=F) (X:=Batch F)).fst.fst.fst x v
    (fun i => ((d i).rect q.le _).1)
  have b := layers_paid (thin_product F δ q) q.le x c d
  let z := fun i => (base (x i),layers (x i) (axes (x i)))
  exact (Paid.input.pair a).seq
    ((Paid.input.pair b).seq (collect_paid q.le z c (fun i => (d i).toSized)))

open Dimensions

structure Conditions (x : Batch F) (n M L c p : ℕ) : Prop extends Supported x where
  large : Large (cols x) (rows x) M L
  width : step x = stride (cols x) (rows x) M L
  sources : rank x ≤ M*L
  horizontal : cols x ≤ n
  vertical : rows x ≤ n
  cover : ∀ j < rows x, L * #(group (rank x) (fun i => x.2.1 i j)) ≤ L*c + p

variable {M L p : ℕ}

theorem Conditions.sized (d : Conditions x n M L c p) : Sized x := by
  have u := d.large.fit
  rw [← d.width] at u
  exact ⟨d.width.symm ▸ d.large.positive, u.trans (min_le_right ..),
    u.trans (min_le_left ..), d.sources.trans (d.large.lo.trans (min_le_left ..))⟩

theorem Conditions.fit (d : Conditions x n M L c p) :
    Fit x (copies (step x) L c p) :=
  ⟨d.sized,d.toSupported,fun j hj => rounded d.large.scale d.sized.pos (d.cover j hj)⟩

/-- The final bound has the cost of the area per lifetime intersection
and an additive cost per off-chain visit. The exponent loss depends on
the smaller dimension. -/
theorem Conditions.bound (d : Conditions x n M L c p) (q : 0 ≤ δ) :
    time δ x (copies (step x) L c p) ≤
      ((min (cols x) (rows x) : ℕ):ℝ)^δ *
        ((cols x*rows x*(c+5) + 2*n*M*p:ℕ):ℝ) := by
  have h := d.large.charge (p:=p) (c:=c) d.horizontal d.vertical d.sources
  rw [← d.width] at h
  rw [time,factor,mul_comm (cols x:ℝ),mul_assoc]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · apply Real.rpow_le_rpow (by positivity) _ q
    have hh := d.large.fit
    rw [← d.width] at hh
    exact Nat.cast_le.mpr hh
  · exact_mod_cast h

theorem paid_bound (q : 0 < δ) (x : I → Batch F) (n M L c p : I → ℕ)
    (d : ∀ i, Conditions (x i) (n i) (M i) (L i) (c i) (p i)) :
    Paid F x (fun i => run (x i)) (fun i =>
      ((min (cols (x i)) (rows (x i)) : ℕ):ℝ)^δ *
        ((cols (x i)*rows (x i)*(c i+5) + 2*n i*M i*p i:ℕ):ℝ)) :=
  (paid_run q x _ (fun i => (d i).fit)).mono (fun i => (d i).bound q.le)

end NR15.Flag.Interval
