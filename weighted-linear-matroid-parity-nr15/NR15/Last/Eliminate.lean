import NR15.Last.Loop
import NR53.FastProduct
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Last

open NR53 NR53.Skew NR15.Root.Index NR15.Root.DNS Finset
variable {F : Type} [Field F] [DecidableEq F]
  {n m k u w t l d R G : ℕ} {X Y A : Grid F} {s z : Stack} {y : Answer}
  {P Q S T : Finset ℕ} {J : Type} [Fintype J] {j : J → ℕ} {c : J → F}
variable {I : Type*} {β : Type} {a : I → Grid F} {b r : I → Stack} {g : I → ℕ} {fee : I → ℝ}

open NR53.Elim

theorem fixed_lesser {a b : β → ℕ} (h : Fixed F a) (v : Fixed F b) :
    Fixed F (fun x => min (a x) (b x)) :=
  (h.dec (h.dec v)).congr fun _ => by omega

def fee₁ (s z : Stack) := wideTime (5/2) (s.1+1) (z.1+(s.1+1))

theorem ceiling (s z : Stack) : (s.1:ℝ) ≤ fee₁ s z ∧
    (z.1:ℝ) ≤ fee₁ s z ∧ (s.1:ℝ)*z.1 ≤ fee₁ s z := by
  have e := wide_box (Nat.succ_pos s.1) (Nat.le_add_left (s.1+1) z.1) (by norm_num : (2:ℝ) ≤ 5/2)
  have p : (s.1:ℝ) ≤ ((s.1+1:ℕ):ℝ) := Nat.cast_le.mpr (by omega)
  have q : (z.1:ℝ) ≤ ((z.1+(s.1+1):ℕ):ℝ) := Nat.cast_le.mpr (by omega)
  exact ⟨p.trans e.1,q.trans e.2.1,(mul_le_mul p q (by positivity) (by positivity)).trans e.2.2⟩

theorem unit_fee (s z : Stack) : 1 ≤ fee₁ s z :=
  (show (1:ℝ) ≤ ((s.1+1:ℕ):ℝ) from by simp).trans
    (wide_box (Nat.succ_pos s.1) (Nat.le_add_left (s.1+1) z.1) (by norm_num : (2:ℝ) ≤ 5/2)).1

abbrev unpack (a : I → Grid F) (b r : I → Stack) (g : I → ℕ) (i : I) : Request F :=
  ((a i,b i,r i),g i)

theorem pay_label (f : ∀ i, fee₁ (b i) (r i) ≤ fee i) :
    Paid F (unpack a b r g) (fun i => label (a i) (b i) (r i)) fee := by
  have h : Budget fee := fun i => (unit_fee _ _).trans (f i)
  have x := Fixed.var (F:=F) (X:=Request F)
  have z := Fixed.var (F:=F) (X:=(Request F × ℕ) × ℕ)
  have y := z.fst.fst.fst
  have grid := x.fst.snd.fst.fst.payRect x.fst.snd.snd.fst
    ((y.fst.get (y.snd.fst.snd.get z.fst.snd)).get (y.snd.snd.snd.get z.snd))
    (unpack a b r g) h (fun i => by
      have e := ceiling (b i) (r i)
      exact ⟨e.1.trans (f i),e.2.1.trans (f i),e.2.2.trans (f i)⟩)
  have n := x.fst.snd.fst.fst.inc (.num 1)
  have w := x.fst.snd.snd.fst
  have pre := ((n.pair (w.pair (w.inc n))).paid (unpack a b r g) h).pair grid
  have p : ProductSpec F (5/2) (fun n b => b ≤ n) := by
    convert square_product F (1/4) (by norm_num) using 1
    norm_num
  exact (pre.seq ((paid_eliminate p (by norm_num) (fun i => (b i).1+1)
    (fun i => (r i).1) (fun i => (r i).1+((b i).1+1)) (fun i => board (a i) (b i) (r i))
    (fun _ => by omega) (fun _ => Nat.le_add_right _ _) (fun _ => Nat.le_add_left _ _)).mono f)).fst


end NR15.Last
