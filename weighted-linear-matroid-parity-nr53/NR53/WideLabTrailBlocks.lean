import NR53.WideLabTrailLimit
import NR53.SpotWorkCost
import NR53.SpotTapeCost

/-! Use the saved lines to expand every compressed contact to its original location. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Contacts.Remap.Runs.Short
open Finset Nested Postorder Postorder.Split PartialMove Elim Branched
variable {F : Type} [Field F] [DecidableEq F]
  {x : Branched.Shrink F} {d : Table} {a b i j k m n o r t : ℕ} {s : Mem ℕ}
  {ι : Type*} {δ σ : ℝ} {T : ι → ℝ}

abbrev Window (F : Type) := (Issue F × Grid ℕ) × Trail.State F

def window (x : Branched.Shrink F) (d : Table) (s : Mem ℕ) : Window F :=
  (((x,d,s),grid x d),Trail.solved (fold x.order d))

def extract (z : Window F) (i j : ℕ) :=
  let x := z.1.1.1
  let d := z.1.1.2.1
  let s := z.1.1.2.2
  let a := Trail.answerAt d.1 z.2 i j
  let k := a.1
  let o := place d z.1.2 x.count k i j
  let f := a.2.1
  (o,if k < d.1 then
      if decide (peak x d k < x.rows) then f + net x d s k o i * a.2.2.2
      else f + a.2.2.1 * net x d s k o j
    else f)

theorem Sound.extract_value (v : Sound x d s) (r : Trail.Legal (fold x.order d))
    (a : i < x.rows) (b : j < x.width) :
    extract (window x d s) i j = fetch (load x d s) i j := by
  let w := fold x.order d
  obtain ⟨k,h⟩ := w.1.shape.exists_first i j
  obtain ⟨e,p⟩ := v.valid.lookup a b h
  have g := Trail.answer_value r (show i < w.d from a) (show j < w.width from b) h
  change Trail.answerAt d.1 (Trail.solved w) i j =
    (k,w.atStep k i j,if k < d.1 then
      (vec (w.tasks k) (w.atStep k) i,cov (w.tasks k) (w.atStep k) j) else (0,0)) at g
  change extract (window x d s) i j =
    take (load x d s) (compressedAt (loadPage x.order d) i j) i j
  rw [e]
  change (Grove.page w.input).2.2.2 (Batch.tags (Grove.page w.input).1 k) i j = w.atStep k i j at p
  dsimp only [w] at g p
  simp only [extract,window,take,load,g,p]
  by_cases t : k < d.1
  · have c := v.valid.fact.col k (t.trans w.before) i
      (a.trans_le (w.rows.trans w.long))
    have u := v.valid.fact.row k (t.trans w.before) j (b.trans_le w.wide)
    simp only [Nat.zero_add] at c u
    simp only [t,ite_true,c,u]
    rfl
  simp [t]

/-! The new contact stream deposits identical blocks. -/
def putTicket (z : Window F) (a : ℕ) (y : Mem (Grid F)) :=
  let t := z.1.1.1.width
  let i := a/t
  let j := a%t
  let p := extract z i j
  store y p.1 (store (y p.1) i (store (y p.1 i) j p.2))

def spread (z : Window F) := scan (fun _ _ _ => 0) (putTicket z)
def deliver (z : Window F) := spread z (z.1.1.1.rows*z.1.1.1.width)

theorem Sound.spread_eq (v : Sound x d s) (r : Trail.Legal (fold x.order d))
    (g : a ≤ x.rows*x.width) :
    spread (window x d s) a = fill (load x d s) a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    have p : 0 < x.width := Nat.pos_of_ne_zero (by intro h;rw [h,Nat.mul_zero] at g;omega)
    have u := (Nat.div_lt_iff_lt_mul p).2 (show a < x.rows*x.width from g)
    have h := v.extract_value r u (Nat.mod_lt a p)
    rw [spread,scan,fill,scan,putTicket,depositAt]
    change store (spread (window x d s) a) (extract (window x d s) (a/x.width) (a%x.width)).1
      (store (spread (window x d s) a (extract (window x d s) (a/x.width) (a%x.width)).1) (a/x.width)
        (store (spread (window x d s) a (extract (window x d s) (a/x.width) (a%x.width)).1 (a/x.width))
          (a%x.width) (extract (window x d s) (a/x.width) (a%x.width)).2)) = _
    rw [h,ih (Nat.le_of_succ_le g)]
    rfl

theorem Sound.deliver_eq (v : Sound x d s) (r : Trail.Legal (fold x.order d)) :
    deliver (window x d s) = build x.order d := (v.spread_eq r le_rfl).trans v.finish_eq

/-! Perform the residual scalar corrections and write all blocks at rectangular cost. -/
section
variable {X : Type} {z : X → Window F} {f g : X → ℕ}

theorem fixed_answer (w : Fixed F z) (i : Fixed F f) (j : Fixed F g) :
    Fixed F (fun l => Trail.answerAt (z l).1.1.2.1.1 (z l).2 (f l) (g l)) := by
  have t := (w.snd.snd.get i).get j
  have n := w.fst.fst.snd.fst.fst
  have r := (w.snd.fst.get i).get j
  exact (t.fst.eq (.num 0)).by_test
    (n.pair (r.pair ((Fixed.lit 0).pair (Fixed.lit 0))))
    ((t.fst.dec (.num 1)).pair t.snd)

theorem fixed_extract (w : Fixed F z) (i : Fixed F f) (j : Fixed F g) :
    Fixed F (fun l => extract (z l) (f l) (g l)) := by
  have y := fixed_answer w i j
  have k := y.fst
  have a := w.fst.fst.fst
  have d := w.fst.fst.snd.fst
  have u := w.fst.fst.snd.snd
  have c := w.fst.snd.get k
  have t := (k.lt d.fst).by_test (fixed_max (c.get i) (c.get j)) a.snd.snd.fst
  have r := y.snd.fst
  have h := (fix_peak a d k).lt a.fst.fst.snd
  have b := r.add ((fix_net a d u k t i).mul y.snd.snd.snd)
  have q := r.add (y.snd.snd.fst.mul (fix_net a d u k t j))
  exact t.pair ((k.lt d.fst).by_test (h.branch b q) r)

theorem pay_deliver (v : ι → Window F) (b : Budget T)
    (m : ∀ i, ((v i).1.1.1.rows:ℝ)*(v i).1.1.1.width ≤ T i) :
    Paid F v (fun i => deliver (v i)) T := by
  have x := Fixed.var (F:=F) (X:=Window F)
  have y := Fixed.var (F:=F) (X:=(Window F × ℕ) × Mem (Grid F))
  have z := y.fst.fst
  have n := z.fst.fst.fst.fst.fst.fst
  have i := y.fst.snd.quot n
  have j := y.fst.snd.rem n
  have p := fixed_extract z i j
  have o := y.snd.get p.fst
  have w := x.fst.fst.fst.fst.fst
  exact (w.snd.times w.fst).payScan (Fixed.lit 0).empty.empty.empty
    (y.snd.put p.fst (o.put i ((o.get i).put j p.snd))) v b
    (fun i => by rw [Nat.cast_mul];exact m i)

end

/-! Charge block expansion to the measured paths and coordinate directory. -/
theorem light_blocks (P : ProductSpec F σ (fun n b => b ≤ n)) (h : 2 < σ)
    (v : ι → Issue F) (g : ∀ i, Sound (v i).1 (v i).2.1 (v i).2.2)
    (r : ∀ i, Trail.Legal (fold (v i).1.order (v i).2.1))
    (t : ∀ i, tapeTime (v i).1 (v i).2.1 ≤ T i)
    (c : ∀ i, Trail.cost σ (fold (v i).1.order (v i).2.1) ≤ T i) :
    Paid F v (fun i => build (v i).1.order (v i).2.1) T := by
  let w := fun i => fold (v i).1.order (v i).2.1
  have m (i) := (Trail.area_cost σ (w i)).trans (c i)
  have b : Budget T := (budget w).grow m
  have u := Paid.input (F:=F) (a:=v) (T:=T)
  have f := (u.fst.pair u.snd.fst).seq ((paid_grid _).mono
    (fun i => (tape_room _ _).1.trans (t i)))
  have y := (pay_fold v g).mono m
  have p := y.seq ((Trail.paid_solved P h w).mono c)
  have s (i) : (((v i).1.rows:ℝ)*(v i).1.width) ≤ T i :=
    (mul_le_mul (Nat.cast_le.mpr (w i).rows) (Nat.cast_le.mpr (w i).wide)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans (m i)
  exact ((u.pair f).pair p).seq ((pay_deliver
    (fun i => window (v i).1 (v i).2.1 (v i).2.2) b s).congr
      (fun i => (g i).deliver_eq (r i)))

end NR53.Contacts.Remap.Runs.Short
