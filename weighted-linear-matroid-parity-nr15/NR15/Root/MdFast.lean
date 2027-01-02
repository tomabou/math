import NR15.Flag.FacePay
import NR15.Flag.Tiles
import NR15.Press.Estimate
import NR53.WideLabSurveyResult

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Mid
open NR53 NR53.Branched.UpperFile
open NR53.Front (Pile)
open NR53.Wedge Spin Spin.Deferred Wedge.Recover

open NR53.Phys NR53.Phys.Reader.Collect.Balance NR53.Branched.Rescan.Period
open NR15.Flag Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ : ℝ}
  {n h s t m j d D i l k : ℕ} {T : ι → ℝ}
  {x : Wave F} {M : Mem (Pile F)} {Z : List (Fin x.width)}
  {sides₀ : Fin x.width → Bool} {root ρ : Fin x.width → Fin x.width}
  {c : Upper (Fin x.width)} {π τ : Fin x.width → ℤ}
  {Q : FamilyOut F (Fin x.width)} {Δ : Set (Fin x.width)} {W : List (Fin x.width)}
  {A : Form F (Fin x.width → F)}
  {A₀ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F)}
  {u y : Ext F (Fin x.width → F)} {w b : ℤ}
variable {N H S L P : ι → ℕ} {X : ι → Wave F} {B : ι → Mem (Pile F)} {G : ι → NR53.Job F}


namespace Flat
open NR15.Flag.Panel

def pad (x : Job F) (h : ℕ) : Job F := ((h*h,x.1.2),x.2)

theorem charged (e : 0 < δ) (lim : ∀ i, Limits (H i) (G i).1.2 (S i))
    (tall : ∀ i, (G i).1.1 ≤ H i * H i)
    (room : ∀ i, H i * H i ≤ N i) (go : ∀ i, L i ≤ N i)
    (fr : ∀ i, 0 < (G i).1.1) (col : ∀ i, 0 < L i) :
    Paid F (fun i => ((G i,L i),H i,N i)) (fun i => wide (G i) (L i))
      (fun i => fee δ (H i) (S i) (N i)) := by
  let X := fun i => ((G i,L i),H i,N i)
  let Y := fun i => pad (G i) (H i)
  let T := fun i => fee δ (H i) (S i) (N i)
  let f := Fixed.var (F:=F) (X:=(Job F × ℕ) × ℕ × ℕ)
  have g : ∀ i, ((H i*H i:ℕ):ℝ)*N i ≤ T i := fun i => (lim i).area e.le _
  have p (i) : 0 < H i * H i := (fr i).trans_le (tall i)
  have q (i) : 0 < N i := (col i).trans_le (go i)
  have b : Budget T := ((Budget.of_nat p).mul (Budget.of_nat q)).grow g
  have w : Paid F X (fun i => ((Y i,N i),H i)) T :=
    (((((f.snd.fst.times f.snd.fst).pair f.fst.fst.fst.snd).pair f.fst.fst.snd).pair
      f.snd.snd).pair f.snd.fst).paid X b
  have z := w.seq (paid_wide e Y H S N (fun _ => rfl) lim room)
  let v := Fixed.var (F:=F) (X:=(((ℕ × ℕ) × Grid F) × ℕ) × ℕ)
  let u := Fixed.var (F:=F) (X:=(ℕ × ℕ) × Grid F)
  let a := fun i => (((G i).1.1,L i),wide (Y i) (N i))
  have input : Paid F X a T :=
    (((f.fst.fst.fst.fst.pair f.fst.snd).paid X b).pair z)
  refine (input.seq (Fixed.payRect u.fst.fst u.fst.snd
    ((v.fst.fst.snd.get v.fst.snd).get v.snd) a b
    (fun i => box_le (p i) (q i) (tall i) (go i) (g i)))).congr ?_
  intro i
  apply rectangle_congr
  intro j k uj uk
  exact rectangle_in _ (uj.trans_le (tall i)) (uk.trans_le (go i))


open NR53.Flip
theorem run_flat (y : ι → Packet F) (H N : ι → ℕ)
    (b : Budget T)
    (h : ∀ i, 0 < (y i).2.1.1) (l : ∀ i, height (y i) ≤ (y i).1.1.1)
    (u : ∀ i, (height (y i):ℝ) * (y i).1.1.1 ≤ T i)
    (a : Paid F y (fun i => answer (y i)) T)
    (r : Paid F (fun i => ((job (y i),(y i).1.1.1),H i,N i)) (fun i => prod (y i)) T) :
    Paid F (fun i => (y i,H i,N i)) (fun i => Flip.execute (y i)) T := by
  have fm (i) : (y i).2.1.1 ≤ height (y i) := le_max_left _ _
  have rm (i) : (y i).2.2.2.1 ≤ height (y i) := le_max_right _ _
  have mp := fun i => (h i).trans_le (fm i)
  have np := fun i => (mp i).trans_le (l i)
  have z := Fixed.var (F:=F) (X:=Packet F)
  have v := Fixed.var (F:=F) (X:=(Packet F × ℕ) × ℕ)
  have w := v.fst.fst
  have k := w.snd.snd.snd.snd.get v.fst.snd
  have c := w.snd.fst.snd.get v.snd
  have t := (w.fst.snd.get k).branch
    (Fixed.by_test (k.eq c) ((Fixed.lit 0).sub (.lit 1)) (.lit 0)) (fixed_cell w.fst.fst k c)
  have d : Paid F y (fun i => left (y i)) T :=
    Fixed.payRect fixed_height z.snd.fst.fst t y b
      (fun i => box_le (mp i) (np i) le_rfl ((fm i).trans (l i)) (u i))
  have p := Paid.input (F:=F) (a:=y) (T:=T)
  have v := Paid.input (F:=F) (a:=fun i => (y i,H i,N i)) (T:=T)
  have e := ((v.fst.seq ((((fixed_height.paid y b).pair p.snd.fst.fst).pair
    (d.pair a)).pair p.fst.fst.fst)).pair v.snd).seq r
  have x := Fixed.var (F:=F) (X:=Packet F × Grid F)
  have g := Fixed.var (F:=F) (X:=((Packet F × Grid F) × ℕ) × ℕ)
  have s := g.fst.fst.fst
  have k := s.snd.snd.snd.snd.get g.fst.snd
  have q := ((s.fst.snd.get k).either (s.fst.snd.get g.snd)).branch (.lit 0)
    (fixed_cell s.fst.fst k g.snd)
  have o := q.sub ((g.fst.fst.snd.get g.fst.snd).get g.snd)
  have box := fun i => box_le (mp i) (np i) (rm i) le_rfl (u i)
  have final : Paid F (fun i => (y i,H i,N i)) (fun i => out (y i)) T :=
    (v.fst.pair e).seq (Fixed.payRect x.fst.snd.snd.snd.fst x.fst.fst.fst.fst o _ b box)
  exact v.fst.fst.fst.fst.pair (v.fst.snd.snd.fst.pair
    ((v.fst.snd.snd.snd.pair final).seq (paid_write _ b (fun i => (box i).1))))


theorem paid (e : 0 < δ) (x : ι → Flip.Request F)
    (lim : ∀ i, Limits (H i) (Flip.build (x i)).2.1.1 (S i))
    (tall : ∀ i, Flip.height (Flip.build (x i)) ≤ H i * H i)
    (room : ∀ i, H i * H i ≤ N i) (go : ∀ i, (x i).1.1 ≤ N i)
    (fr : ∀ i, Flip.height (Flip.build (x i)) ≤ (x i).1.1)
    (col : ∀ i, 0 < (x i).1.1) :
    Paid F (fun i => (x i,H i,N i)) (fun i => Flip.run (x i))
      (fun i => fee δ (H i) (S i) (N i)) := by
  let X := fun i => (x i,H i,N i)
  let y := fun i => Flip.build (x i)
  let T := fun i => fee δ (H i) (S i) (N i)
  have g : ∀ i, ((H i*H i:ℕ):ℝ)*N i ≤ T i := fun i => (lim i).area e.le _
  have p (i) : 0 < H i * H i := Nat.mul_pos (lim i).pos (lim i).pos
  have q (i) : 0 < N i := (col i).trans_le (go i)
  have b : Budget T := ((Budget.of_nat p).mul (Budget.of_nat q)).grow g
  have m (i) : ((x i).1.1:ℝ) ≤ T i :=
    (Nat.cast_le.mpr (go i)).trans ((le_mul_of_one_le_left (by positivity)
      (Nat.one_le_cast.mpr (p i))).trans (g i))
  let Y := fun i => (y i,H i,N i)
  have w := Paid.input (a:=X) (F:=F) (T:=T)
  have a : Paid F X Y T := (w.fst.seq (Flip.paid_build x b m)).pair w.snd
  apply a.seq
  have z := Fixed.var (F:=F) (X:=Flip.Packet F × ℕ × ℕ)
  apply Paid.test (p:=fun i => (y i).2.1.1 = 0) b ((z.fst.snd.fst.fst.eq (.num 0)).paid Y b)
  · exact (Paid.input (F:=F)).fst.fst.fst.congr (fun i => (ite_eq_left i.property).symm)
  let U := {i // ¬(y i).2.1.1 = 0}
  let j := fun i : U => i.val
  have k (i : U) : 0 < (y (j i)).2.1.1 := Nat.pos_of_ne_zero i.property
  have u (i : U) : (Flip.height (y (j i)):ℝ) * (y (j i)).1.1.1 ≤ T (j i) :=
    (mul_le_mul (Nat.cast_le.mpr (tall (j i))) (Nat.cast_le.mpr (go (j i))) (by positivity)
      (by positivity)).trans (g (j i))
  have h := Flip.paid_answer (fun i => y (j i)) (fun i => b (j i)) k (fun i => fr (j i)) u
    (square_product F (δ/2) (by linarith)) (by linarith)
    (fun i => ((lim (j i)).reads e ((x (j i)).1.1)).trans (by unfold T fee;gcongr; exact go _))
  have o := run_flat (fun i => y (j i)) (fun i => H (j i)) (fun i => N (j i))
    (fun i => b (j i)) k (fun i => fr (j i)) u h
    (charged (G:=fun i => Flip.job (y (j i))) (S:=fun i => S (j i))
      (L:=fun i => (x (j i)).1.1) e (fun i => lim (j i)) (fun i => tall (j i))
      (fun i => room (j i)) (fun i => go (j i))
      (fun i => (k i).trans_le (le_max_left _ _)) (fun i => col _))
  exact o.congr (fun i => (ite_eq_right i.property).symm)

end Flat
end NR15.Root.Mid

