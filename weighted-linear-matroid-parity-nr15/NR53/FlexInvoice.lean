import NR53.FlexArray
import NR53.FlexSeries

/-! Concatenation of stored command lists uses scalar comparisons and one array lookup per output entry. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Held.Online.Flex
open Finset Sweep
open Windows.Pending (span)
variable {F X : Type} [Field F] [DecidableEq F]
  {n m k i j h r s t w l : ℕ} {B A : Grid F}
  {b o : Bool} {z y : Frame F} {d e : Offset F} {v : F} {q : Command F}
  {p u : Mem ℕ} {g : Mem Bool} {a : Ray F}

section
variable {I : Type*} {T : I → ℝ} {x : I → X}
  {n₁ m₁ : X → ℕ} {A₁ B₁ : X → Tape F}

theorem fixed_stitch {i : X → ℕ} (a : Fixed F A₁) (n : Fixed F n₁) (d : Fixed F B₁)
    (l : Fixed F i) : Fixed F (fun x => stitch (A₁ x) (n₁ x) (B₁ x) (i x)) :=
  Fixed.by_test (l.lt n) (a.get l) (d.get (l.dec n))

theorem paid_stitch (a : Fixed F A₁) (n : Fixed F n₁) (d : Fixed F B₁)
    (m : Fixed F m₁) (x : I → X) (h : Budget T) (e : ∀ i, (m₁ (x i):ℝ) ≤ T i) :
    Paid F x (fun i => densify (m₁ (x i)) (stitch (A₁ (x i)) (n₁ (x i)) (B₁ (x i)))) T := by
  have t := Fixed.var (F:=F) (X:=X × ℕ)
  have z := fixed_plain (F:=F) (X:=X) (.num 0) (.num 4) (.bit true) (.num 0) (.num 0) (.lit 0)
  exact m.payTab z (fixed_stitch (t.fst.seq a) (t.fst.seq n) (t.fst.seq d) t.snd) x h e

theorem dense_stitch {Q S : Tape F} :
    densify (n+m) (stitch (densify n Q) n (densify m S)) = densify (n+m) (stitch Q n S) := by
  funext i
  by_cases e : i < n+m
  · unfold densify
    rw [tab_in _ _ e,tab_in _ _ e]
    unfold stitch
    split
    next l => exact tab_in _ _ l
    exact tab_in _ _ (by omega)
  simp [densify,tab,e]

theorem combine {k l : I → ℕ} {Q S : I → Tape F}
    (a : Paid F x k T) (n : Paid F x l T)
    (d : Paid F x (fun i => densify (k i) (Q i)) T)
    (v : Paid F x (fun i => densify (l i) (S i)) T)
    (h : Budget T) (e : ∀ i, ((k i+l i:ℕ):ℝ) ≤ T i) :
    Paid F x (fun i => densify (k i+l i) (stitch (Q i) (k i) (S i))) T := by
  have r := Fixed.var (F:=F) (X:=(ℕ × ℕ) × Tape F × Tape F)
  apply ((a.pair n).pair (d.pair v)).seq
  exact (paid_stitch r.snd.fst r.fst.fst r.snd.snd (r.fst.fst.inc r.fst.snd) _ h e).congr
    (fun _ => dense_stitch)

end

/-! The full list of transfers for a merge or opening costs linear time in the number of axes plus the actual mask lengths. Both source and destination histograms are computed here. -/
section
variable {I : Type*} {T : I → ℝ} {x : I → X}
  {n₁ m₁ r₁ t₁ w₁ : X → ℕ} {p₁ u₁ : X → Mem ℕ}
  {b₁ o₁ : X → Bool} {c₁ : X → Charts} {a₁ : X → Mem Bool}

def sideWork (n m : ℕ) (p u : Mem ℕ) (o b : Bool) :=
  work n (span m n b) o (tables n m p u)

def invoice (n m : ℕ) (p u : Mem ℕ) (o : Bool) :=
  sideWork n m p u o true + sideWork n m p u o false

theorem invoice_pos (n m : ℕ) (p u : Mem ℕ) (o : Bool) :
    n+1+(n+1) ≤ invoice n m p u o :=
  Nat.add_le_add (work_ge ..) (work_ge ..)

theorem paid_side (l : Fixed F t₁) (b : Bool) (o : Fixed F o₁)
    (n : Fixed F n₁) (m : Fixed F m₁) (p : Fixed F p₁) (u : Fixed F u₁)
    (x : I → X) (v : Budget T)
    (e : ∀ i, (sideWork (n₁ (x i)) (m₁ (x i)) (p₁ (x i)) (u₁ (x i)) (o₁ (x i)) b:ℝ) ≤ T i) :
    Paid F x (fun i => densify (n₁ (x i))
      (series F (t₁ (x i)) b (o₁ (x i)) (n₁ (x i)) (m₁ (x i)) (p₁ (x i)) (u₁ (x i)))) T := by
  have r : Fixed F (fun x => span (m₁ x) (n₁ x) b) := (Fixed.bit b).branch m n
  have d (i) : (n₁ (x i):ℝ) ≤ T i :=
    (Nat.cast_le.mpr ((Nat.le_succ _).trans (work_ge ..))).trans (e i)
  have y := Fixed.var (F:=F) (X:=X × Charts)
  apply (Paid.input.pair (paid_tables n m p u x v d)).seq
  exact paid_line (y.fst.seq l) (.bit b) (y.fst.seq o) (y.fst.seq r)
    y.snd (y.fst.seq n) _ v e

theorem paid_section (l : Fixed F t₁) (o : Fixed F o₁)
    (n : Fixed F n₁) (m : Fixed F m₁) (p : Fixed F p₁) (u : Fixed F u₁)
    (x : I → X) (v : Budget T)
    (e : ∀ i, (invoice (n₁ (x i)) (m₁ (x i)) (p₁ (x i)) (u₁ (x i)) (o₁ (x i)):ℝ) ≤ T i) :
    Paid F x (fun i => densify (n₁ (x i)+n₁ (x i))
      (sectionTape F (t₁ (x i)) (o₁ (x i)) (n₁ (x i)) (m₁ (x i)) (p₁ (x i)) (u₁ (x i)))) T := by
  have r := paid_side l true o n m p u x v
    (fun i => (Nat.cast_le.mpr (Nat.le_add_right _ _)).trans (e i))
  have c := paid_side l false o n m p u x v
    (fun i => (Nat.cast_le.mpr (Nat.le_add_left _ _)).trans (e i))
  apply combine (n.paid x v) (n.paid x v) r c v
  intro i
  exact (Nat.cast_le.mpr ((Nat.add_le_add (Nat.le_succ _) (Nat.le_succ _)).trans
    (invoice_pos ..))).trans (e i)

end

/-! Mask work can be read back from the emitted tape. We count full transfers separately from pair write-backs and ordinary instructions. -/
section
open Classical
variable {Q S : Tape F}

def hits (Q : Tape F) (k : ℕ) (f : Command F → Prop) :=
  ∑ i ∈ range k, if f (Q i) then 1 else 0

def bulks (Q : Tape F) (k : ℕ) := hits Q k (fun q => tag q = 0)
def localCount (Q : Tape F) (k : ℕ) (b : Bool) := hits Q k (fun q => tag q = 1 ∧ dir q = b)

theorem hits_eq (f : Command F → Prop) [DecidablePred f] :
    hits Q k f = #((range k).filter (fun i => f (Q i))) := by
  unfold hits
  rw [Finset.card_filter]
  apply sum_congr rfl
  intro i _
  split_ifs <;> rfl

theorem hits_join (f : Command F → Prop) :
    hits (stitch Q n S) (n+m) f = hits Q n f + hits S m f := by
  unfold hits
  rw [sum_range_add]
  congr 1
  · exact sum_congr rfl fun i l => by rw [stitch,ite_eq_left (mem_range.mp l)]
  exact sum_congr rfl fun i _ => by rw [stitch,ite_eq_right (show ¬ n+i < n by omega),Nat.add_sub_cancel_left]

theorem idle_hits (f : Command F → Prop) (h : ∀ i < k, ¬ f (Q i)) : hits Q k f = 0 :=
  sum_eq_zero (fun _ l => ite_eq_right (h _ (mem_range.mp l)))

theorem cost_side :
    sideWork n m p u o b = n+1 + bulks (series F t b o n m p u) n * span m n b := by
  rw [sideWork,work_eq (F:=F) (t:=t) (b:=b),bulks,hits_eq]
  rfl

theorem cost_section (h : m ≤ n) :
    invoice n m p u o ≤ 2*(n+1) + bulks (sectionTape F t o n m p u) (n+n)*n := by
  rw [invoice,cost_side (F:=F) (t:=t),cost_side (F:=F) (t:=t),
    sectionTape]
  unfold bulks
  rw [hits_join,add_mul]
  rw [show 2*(n+1) = n+1+(n+1) by ring,add_add_add_comm (n+1)]
  exact Nat.add_le_add le_rfl (Nat.add_le_add (Nat.mul_le_mul_left _ h) le_rfl)

end

end NR53.Held.Online.Flex
