import NR53.TwigReader
import NR53.FlagScan
import NR53.PeakTest

/-! The affected prefix includes all rows, and extends to all coordinates exactly when a row was inserted. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Strand
open Front OrderTree Splice Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ} {d : Ids}
variable {H : ℕ} {a : Strip F} {b : Fin n → Fin n} {l₁ : Union.Links}
open Skew.Hubs.Strand
variable {Y : Type} {r : I → X} {A : I → Strip F} {D : I → Ids}
  {K : I → ℕ} {V : I → Links} {L : I → Union.Links} {U : I → ℝ}
  {B : I → Mem ℕ} {C : I → Mem ℕ} {Z : I → Display F}
open Front.Look Scope Reserve.Panel
variable {G : I → Front.Data F} {P : I → Tablet F} {W : I → ℕ}
  {Q : I → Front.Card F} {J : I → ℕ} {Ω : I → Scope.Plate F}
open NR53.OrderTree.Log.Renew
variable {p : Cue.Pool} {q : I → Cue.Pool} {S : I → Surface F} {m₀ n₀ : I → ℕ}
variable {M : I → Splice.Manual F} {V₀ : I → Mem Recall.Label} {A₀ : I → Reserve.Header}
  {W₀ : I → Bool}

def hasRow (m : ℕ) (p : Cue.Pool) :=
  flagged p.2.1.1 (fun k => decide (p.2.1.2 k < m))

def reach (m n : ℕ) (p : Cue.Pool) :=
  if hasRow m p then n else if p.2.1.1 = 0 then 0 else if m < n then m else n

theorem row_iff : hasRow m p = true ↔ ∃ k < m, Reserve.occurs (once p) k := by
  simp only [hasRow,flagged_iff,decide_eq_true_eq,once_occurs,← Cue.occurs_iff]
  unfold Reserve.occurs
  exact ⟨fun ⟨i,a,b⟩ => ⟨_,b,i,a,rfl⟩,fun ⟨_,a,i,b,e⟩ => ⟨i,b,e.symm ▸ a⟩⟩

theorem reach_le (m n : ℕ) (p : Cue.Pool) : reach m n p ≤ n := by
  unfold reach;split_ifs <;> omega

theorem reached (a : Reserve.occurs (once p) j) (v : i < n)
    (u : i < breadth m n j) : i < reach m n p := by
  unfold reach
  split
  · exact v
  next g =>
    rw [breadth,ite_eq_right (fun b => g (row_iff.mpr ⟨j,b,a⟩))] at u
    obtain ⟨k,t,_⟩ := Cue.occurs_iff.mpr (once_occurs.mp a)
    rw [ite_eq_right (Nat.ne_of_gt (Nat.zero_lt_of_lt t))]
    split <;> omega

theorem reach_bill (m n : ℕ) (p : Cue.Pool) :
    reach m n p ≤ volumeOf m n (once p) := by
  unfold reach
  split
  next g =>
    obtain ⟨j,b,k,t,e⟩ := row_iff.mp g
    have r : Reserve.count m n ((once p).2 k) ≤ volumeOf m n (once p) :=
      single_le_sum (f:=fun l => Reserve.count m n ((once p).2 l))
        (fun _ _ => Nat.zero_le _) (mem_range.mpr t)
    rw [e,Reserve.count,ite_eq_left b] at r
    omega
  next _ =>
    split
    · exact Nat.zero_le _
    next e =>
      have a : Reserve.occurs (once p) (p.2.1.2 0) :=
        once_occurs.mpr (Cue.occurs_iff.mp ⟨0,Nat.pos_of_ne_zero e,rfl⟩)
      obtain ⟨k,t,d⟩ := a
      have r : Reserve.count m n ((once p).2 k) ≤ volumeOf m n (once p) :=
        single_le_sum (f:=fun l => Reserve.count m n ((once p).2 l))
          (fun _ _ => Nat.zero_le _) (mem_range.mpr t)
      unfold Reserve.count at r
      split_ifs at r ⊢ <;> omega

theorem paid_reach (a : Paid F r m₀ T) (b : Paid F r n₀ T) (u : Paid F r q T)
    (h : Budget T) (e : ∀ i, ((q i).2.1.1:ℝ) ≤ T i) :
    Paid F r (fun i => reach (m₀ i) (n₀ i) (q i)) T := by
  have z := Fixed.var (F:=F) (X:=(ℕ × Cue.Pool) × ℕ)
  have l := (a.pair u).seq (Fixed.right.snd.fst.fst.flagged
    ((z.fst.snd.snd.fst.snd.get z.snd).lt z.fst.fst) (fun i => (m₀ i,q i)) h e)
  exact ((l.pair u.snd.fst.fst).pair (a.pair b)).thenFixed
    (Fixed.left.fst.branch Fixed.right.snd
      (.by_test (Fixed.left.snd.eq (.num 0)) (.num 0)
        (Fixed.by_test (Fixed.right.fst.lt Fixed.right.snd) Fixed.right.fst Fixed.right.snd))) h

/-! A keyed maximum over the affected prefix, with the point query charged inside the loop. -/
section
variable {Z₁ : I → Drawer F} {N₁ : I → ℕ} {pins : I → Mem ℕ}

theorem paid_race (a : Paid F r Z₁ T) (b : Paid F r N₁ T) (h : Budget T)
    (e : ∀ i, (N₁ i:ℝ)*queryRate (Z₁ i).1 ≤ T i) :
    Paid F r (fun i => race (Z₁ i) (N₁ i)) T := by
  apply (a.pair b).seq
  let v := fun i => (queryRate (Z₁ i).1:ℝ)
  have w : Budget v := query_budget (S:=fun i => (Z₁ i).1) (fun _ => le_rfl)
  let run := fun i => ByKey.collect (branchAt (Z₁ i).1) (rival (Z₁ i))
    (score (Z₁ i).1 (Z₁ i).2.1) (fun j => j+1)
  suffices Paid F (fun i => (Z₁ i,N₁ i)) (fun i => run i (N₁ i)) T from this.snd
  have empty := Fixed.num (X:=Drawer F × ℕ) (F:=F) 0 |>.empty
  apply Paid.loop (n:=N₁) (s:=run) h w 1 (by simpa using e) Paid.input.snd
    ((empty.pair empty).paid _ h)
  let z := fun j : Tick N₁ => (((Z₁ j.1,N₁ j.1),j.2.val),run j.1 j.2.val)
  have p := Paid.input (F:=F) (a:=z) (T:=fun j => v j.1)
  have g := p.fst.fst.fst
  have j := p.fst.snd
  have ht : Budget (fun j : Tick N₁ => v j.1) := fun j => w j.1
  have f := paid_rival g j (fun _ => le_rfl)
  have k := paid_branchAt g.fst j ht
  have u := paid_score g.fst g.snd.fst j ht
  have t := Fixed.var (F:=F) (X:=(Bool × ℕ) × ℕ × ℕ × ByKey.Map)
  have y := t.snd.snd.snd
  have key := t.fst.snd
  have l := t.snd.fst.inc (Fixed.num 1)
  have d := (y.fst.put key l).pair (y.snd.put key (t.snd.snd.fst.inc (.num 1)))
  exact ((f.pair k).pair (u.pair (j.pair p.snd))).thenFixed
    (t.fst.fst.branch (Fixed.by_test ((y.fst.get key).lt l) d y) y) ht

theorem paid_choosePin (a : Paid F r Z₁ T) (b : Paid F r pins T) (j : Paid F r J T)
    (e : ∀ i, (queryRate (Z₁ i).1:ℝ) ≤ T i) :
    Paid F r (fun i => choosePin (Z₁ i) (pins i) (J i)) T := by
  have u := (paid_inspect a.fst j e).fst.fst.snd.snd
  have l := (paid_headerAt a.fst j e).fst
  have t := Fixed.var (F:=F) (X:=(Bool × ℕ) × Mem ℕ × ℕ)
  have z := t.snd.fst.get t.fst.snd
  exact ((u.pair j).pair (b.pair l)).thenFixed
    (t.fst.fst.branch t.fst.snd (Fixed.by_test (z.eq (.num 0)) t.snd.snd (z.dec (.num 1))))
      (query_budget e)

/-! Compute only the challenging maxima. An empty queue makes the entire candidate scan empty. -/
def extentOf (d : Drawer F) := reach (rowsOf d.1) (lengthOf d.1) d.2.2.1
def leaders (d : Drawer F) := race d (extentOf d)

theorem paid_leaders (a : Paid F r Z₁ T)
    (e : ∀ i, (tabWork (Z₁ i).1 (Z₁ i).2.2.1:ℝ) ≤ T i) :
    Paid F r (fun i => leaders (Z₁ i)) T := by
  have h : Budget T := fun i => le_trans
    (by rw [← Nat.cast_one,Nat.cast_le];unfold tabWork;omega) (e i)
  have b := a.fst.snd.fst.fst.fst
  have k := paid_reach b.snd b.fst a.snd.snd.fst h
    (fun i => le_trans (Nat.cast_le.mpr (by unfold tabWork;omega)) (e i))
  refine paid_race a k h (fun i => le_trans ?_ (e i))
  rw [← Nat.cast_mul,Nat.cast_le]
  exact (Nat.mul_le_mul_right _ (reach_bill ..)).trans
    ((Nat.le_add_left _ _).trans (Nat.le_succ _))

theorem leaders_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (Drawer F) (Mem ℕ)) (C : ℕ), ∀ z,
      (p.run z).1 = leaders z ∧ (p.run z).2 ≤ C*tabWork z.1 z.2.2.1 := by
  have a := Paid.input (F:=F) (a:=id (α:=Drawer F))
    (T:=fun z => (tabWork z.1 z.2.2.1:ℝ))
  obtain ⟨p,C,t⟩ := paid_leaders a (fun _ => le_rfl)
  exact ⟨p,C,fun z => ⟨(t z).1,by exact_mod_cast
    (show ((p.run z).2:ℝ) ≤ C*(tabWork z.1 z.2.2.1:ℝ) from (t z).2)⟩⟩

end

end NR53.Reserve.Strand
