import NR53.SpliceProbeEntry

/-! Read one correction or one score against the factored matrix and the mixed file. The two access costs add. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Splice
open Front Panel Scope OrderTree
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m i j k : ℕ}
variable {x : I → X} {B : I → Data F} {N K J ℓ : I → ℕ}
  {V : I → Plate F} {D : I → Ids} {Q : I → Index} {Y : I → Stick F}
variable {S : I → Strip F}

theorem paid_score (h : ∀ i, (B i).2.2.1 = shine (ℓ i) (V i))
    (b : Paid F x (fun i => dropGrid (B i)) T) (s : Paid F x S T)
    (r : Paid F x V T) (w : Paid F x ℓ T)
    (y : Paid F x Y T) (j : Paid F x J T)
    (e : ∀ i, (lengthFee (S i) (ℓ i):ℝ) ≤ T i) :
    Paid F x (fun i => score (history (B i) (S i)).1 (Y i) (J i)) T := by
  have u (i) := (length_parts (S i) (ℓ i)).2.trans (e i)
  have l : Budget T := fun i => le_trans (by simp) (u i)
  have a := paid_single b s j l (fun i => (length_parts (S i) (ℓ i)).1.trans (e i))
  exact score_read (A₀:=fun i => singlePane (B i) (S i) (J i)) h a r w y j u

theorem paid_adjust (h : ∀ i, (B i).2.2.1 = shine (ℓ i) (V i))
    (b : Paid F x (fun i => dropGrid (B i)) T) (s : Paid F x S T)
    (r : Paid F x V T) (w : Paid F x ℓ T)
    (n : Paid F x N T) (j : Paid F x J T) (k : Paid F x K T)
    (e : ∀ i, (lengthFee (S i) (ℓ i):ℝ) ≤ T i) :
    Paid F x (fun i => adjust (history (B i) (S i)).1 (N i) (J i) (K i)) T := by
  have u (i) := (length_parts (S i) (ℓ i)).2.trans (e i)
  have l : Budget T := fun i => le_trans (by simp) (u i)
  have a := paid_single b s j l (fun i => (length_parts (S i) (ℓ i)).1.trans (e i))
  exact adjust_read (A₀:=fun i => singlePane (B i) (S i) (J i)) h a r w n j k u

/-! Degree times the sum of the matrix and file costs. An empty list uses constant time. -/
def bill (s : Strip F) (ℓ : ℕ) (q : Index) (i : ℕ) :=
  degree q (i+1) * lengthFee s ℓ

set_option maxHeartbeats 850000 in
theorem contact_list (h : ∀ i, (B i).2.2.1 = shine (ℓ i) (V i))
    (b : Paid F x (fun i => dropGrid (B i)) T) (s : Paid F x S T)
    (r : Paid F x V T) (w : Paid F x ℓ T)
    (y : Paid F x Y T) (d : Paid F x D T) (l : Budget T)
    (e : ∀ i, ((D i).1:ℝ)*(lengthFee (S i) (ℓ i):ℝ) ≤ T i) :
    Paid F x (fun i => sweep (D i) (score (history (B i) (S i)).1 (Y i))) T := by
  apply ((((b.pair s).pair (r.pair w)).pair y).pair d).seq
  have g : Budget (fun i => (lengthFee (S i) (ℓ i):ℝ)) :=
    fun i => le_trans (by simp) (length_parts (S i) (ℓ i)).2
  apply paid_sweep (f:=fun i => score (history (B i) (S i)).1 (Y i)) (D:=D)
    l g Paid.input.snd e
  let f := fun j : I × ℕ =>
    (((((dropGrid (B j.1),S j.1),V j.1,ℓ j.1),Y j.1),D j.1),j.2)
  have u := Paid.input (F:=F) (a:=f) (T:=fun j => (lengthFee (S j.1) (ℓ j.1):ℝ))
  have v := u.fst.fst.fst
  exact paid_score (I:=I × ℕ) (B:=fun j => B j.1) (S:=fun j => S j.1)
    (V:=fun j => V j.1) (ℓ:=fun j => ℓ j.1) (Y:=fun j => Y j.1) (J:=Prod.snd) (fun j => h j.1) v.fst.fst v.fst.snd
    v.snd.fst v.snd.snd u.fst.fst.snd u.snd (fun _ => le_rfl)

theorem paid_ask (h : ∀ i, (B i).2.2.1 = shine (ℓ i) (V i))
    (b : Paid F x (fun i => dropGrid (B i)) T) (s : Paid F x S T)
    (r : Paid F x V T) (w : Paid F x ℓ T)
    (y : Paid F x Y T) (q : Paid F x Q T) (n : Paid F x N T) (l : Budget T)
    (e : ∀ i, (bill (S i) (ℓ i) (Q i) (N i):ℝ) ≤ T i) :
    Paid F x (fun i => ask (history (B i) (S i)).1 (Q i) (Y i) (N i)) T := by
  have d := (q.pair n).thenFixed (Fixed.left.get (Fixed.right.inc (.num 1))) l
  apply contact_list h b s r w y d.fst l
  intro i
  simpa only [bill,degree,Nat.cast_mul] using e i

end NR53.Reserve.Splice
