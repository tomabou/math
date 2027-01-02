import NR53.PiperInput

/-! Keep one maximum and a member list per opening, and mark exactly the two unions required by the next stage. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Borders
open Finset Front Reserve.Bundle
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {i j k n m r s t b : ℕ} {x : I → X} {d e : Ids} {q : Mem Bool}
  {f g : ℕ → Bool} {a : (ℕ × ℕ) × Mem ℕ × Mem ℕ}
  {B : I → Index} {D : I → Ids} {S : I → Shelf}
  {v : Mem ℕ} {A : I → (ℕ × ℕ) × Mem ℕ × Mem ℕ}
  {P Q : I → ℕ → Bool} {K : I → ℕ}
open Reserve.Strand
variable {z : Kit F} {Z : I → Kit F} {r₁ : ℕ}

section

abbrev Board := (Mem ℕ × Index) × Shelf × Shelf

def untouched : Board := ((fun _ => 0,Reserve.base),blank,blank)
def note (b : Board) (k : ℕ) (r : ℕ × Shelf) : Board :=
  ((store b.1.1 k r.1,store b.1.2 k r.2),full b.2.1 r.2.1,enter b.2.2 k)

def sheet (z : Kit F) (d : Ids) :=
  NR53.Tape.fold (fun b i => note b i (result (z,i))) untouched d

open Classical in
theorem sheet_read (z : Kit F) (d : Ids) (i : ℕ) :
    ((sheet z d).1.1 i,(sheet z d).1.2 i) =
      if occurs d i then result (z,i) else (0,blank) := by
  rcases d with ⟨n,f⟩
  induction n with
  | zero => simp [sheet,NR53.Tape.fold,scan,untouched,occurs,Reserve.base]
  | succ n ih =>
    change (store (sheet z (n,f)).1.1 (f n) (result (z,f n)).1 i,
      store (sheet z (n,f)).1.2 (f n) (result (z,f n)).2 i) = _
    have e : occurs (n+1,f) i ↔ occurs (n,f) i ∨ f n = i := Nat.exists_lt_succ_right
    by_cases q : i = f n
    · rw [ite_eq_left (e.mpr (.inr q.symm)),q,store_same,store_same]
    rw [store_other _ _ q,store_other _ _ q,ih]
    simp only [e,Ne.symm q,or_false]

theorem sheet_exact (z : Kit F) (d : Ids) :
    Exact (sheet z d).2.1 ∧ Exact (sheet z d).2.2 := by
  rcases d with ⟨n,f⟩
  induction n with
  | zero => exact ⟨blank_exact,blank_exact⟩
  | succ n ih => exact ⟨full_exact ih.1 _,ih.2.enter _⟩

end

/-! The query, individual stores and every entry of the union are covered by the same price. -/
theorem fixed_untouched : Fixed F (fun _ : X => untouched) :=
  ((Fixed.num 0).empty.pair fixed_base).pair (fixed_blank.pair fixed_blank)

theorem paid_note {B : I → Board} {R : I → ℕ × Shelf} (h : Budget T)
    (u : ∀ i, ((R i).2.1.1:ℝ) ≤ T i) :
    Paid F (fun i => (B i,K i,R i)) (fun i => note (B i) (K i) (R i)) T := by
  let y := fun i => (B i,K i,R i)
  have f := Fixed.var (F:=F) (X:=Board × ℕ × ℕ × Shelf)
  have a := f.fst.fst.fst.put f.snd.fst f.snd.snd.fst
  have b := f.fst.fst.snd.put f.snd.fst f.snd.snd.snd
  have p := Paid.input (F:=F) (a:=y) (T:=T)
  exact ((a.pair b).paid _ h).pair ((Strand.paid_full h p.fst.snd.fst p.snd.snd.snd.fst u).pair
    ((fixed_enter f.fst.snd.snd f.snd.fst).paid _ h))

theorem paid_step {B : I → Board} {Y : I → Task F} (a : ∀ i, Fit (Y i))
    (v : ∀ i, (price (Y i):ℝ) ≤ T i) :
    Paid F (fun i => (B i,Y i))
      (fun i => note (B i) (Y i).2 (result (Y i))) T := by
  have h : Budget T := fun i => (Nat.one_le_cast.mpr (Nat.succ_pos _)).trans (v i)
  have p := Paid.input (F:=F) (a:=fun i => (B i,Y i)) (T:=T)
  apply (p.fst.pair (p.snd.snd.pair (p.snd.seq (paid_result a v)))).seq
  apply paid_note h
  intro i
  exact (Nat.cast_le.mpr (show (result (Y i)).2.1.1 ≤ price (Y i) by
    unfold price;omega)).trans (v i)

/-! A uniform finite loop. Its hypotheses on roots apply only to IDs really read by the code. -/
def bill (z : Kit F) (d : Ids) := NR53.Tape.expense d (fun i => price (z,i)) + 1

theorem paid_sheet (a : ∀ i j, occurs (D i) j → Fit (Z i,j))
    (v : ∀ i, (bill (Z i) (D i):ℝ) ≤ T i) :
    Paid F (fun i => (Z i,D i)) (fun i => sheet (Z i) (D i)) T := by
  let M i := (D i).1
  let U i j := (price (Z i,(D i).2 j):ℝ)
  let S i k := sheet (Z i) (k,(D i).2)
  have b : Budget T := fun i => (Nat.one_le_cast.mpr (Nat.succ_pos _)).trans (v i)
  have e (i j) : 1 ≤ U i j := Nat.one_le_cast.mpr (Nat.succ_pos _)
  have g (i) : (∑ j ∈ range (M i), U i j) ≤ (1:ℕ)*T i := by
    rw [Nat.cast_one,one_mul]
    unfold U
    rw [← Nat.cast_sum]
    exact (Nat.cast_le.mpr (Nat.le_succ _)).trans (v i)
  apply Paid.amortized (n:=M) (s:=S) (U:=U) b (fun i j _ => e i j) 1 g
    Paid.input.snd.fst (fixed_untouched.paid _ b)
  let W := fun j : Tick M => (Z j.1,(D j.1).2 j.2.val)
  have v₀ : ∀ j : Tick M, Fit (W j) := fun j => a j.1 _ ⟨_,j.2.isLt,rfl⟩
  have p := Fixed.var (F:=F) (X:=((Kit F × Ids) × ℕ) × Board)
  have t := p.snd.pair (p.fst.fst.fst.pair (p.fst.fst.snd.snd.get p.fst.snd))
  exact (t.paid _ (fun _ => e _ _)).seq (paid_step v₀ (fun _ => le_rfl))

/-! The directory and the two scalar masks are written in the same loop as the per-root queries. -/
theorem sheet_marks (z : Kit F) (d : Ids) (i : ℕ) :
    (hit (sheet z d).2.1 i ↔ ∃ k, occurs d k ∧ hit (result (z,k)).2 i) ∧
      (hit (sheet z d).2.2 i ↔ occurs d i) := by
  rcases d with ⟨n,f⟩
  induction n with
  | zero => simp [sheet,NR53.Tape.fold,scan,untouched,hit,blank,occurs]
  | succ n ih =>
    have e (j : ℕ) : occurs (n+1,f) j ↔ occurs (n,f) j ∨ f n = j :=
      Nat.exists_lt_succ_right
    constructor
    · change hit (full (sheet z (n,f)).2.1 (result (z,f n)).2.1) i ↔ _
      rw [full_hit (sheet_exact ..).1,ih.1]
      simp only [e,or_and_right,exists_or]
      exact or_congr Iff.rfl ⟨fun g => ⟨_,rfl,g⟩,by rintro ⟨_,rfl,g⟩;exact g⟩
    change hit (enter (sheet z (n,f)).2.2 (f n)) i ↔ _
    rw [(sheet_exact ..).2.enter_hit,ih.2,e,eq_comm (a:=i)]

theorem sheet_at (h : occurs d i) (z : Kit F) :
    (sheet z d).1.1 i = (result (z,i)).1 ∧ (sheet z d).1.2 i = (result (z,i)).2 := by
  have v := sheet_read z d i
  rw [ite_eq_left h] at v
  exact Prod.mk.inj v

/-! A single code and a single numerical constant work for all valid tables and lists, including the empty list. -/
theorem sheet_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (Kit F × Ids) Board) (C : ℕ), ∀ (z : Kit F) (d : Ids),
      (∀ i, occurs d i → Fit (z,i)) →
      (p.run (z,d)).1 = sheet z d ∧ (p.run (z,d)).2 ≤ C*bill z d := by
  let J := {x : Kit F × Ids // ∀ i, occurs x.2 i → Fit (x.1,i)}
  obtain ⟨p,C,v⟩ := paid_sheet (Z:=fun i : J => i.val.1) (D:=fun i => i.val.2)
    (fun i => i.property) (fun _ => le_rfl)
  refine ⟨p,C,fun z d a => ⟨(v ⟨(z,d),a⟩).1,?_⟩⟩
  have g : ((p.run (z,d)).2:ℝ) ≤ (C:ℝ)*(bill z d:ℝ) := (v ⟨(z,d),a⟩).2
  exact_mod_cast g

end NR53.Reserve.Borders
