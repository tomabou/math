import NR53.RecoveryLabels

/-! A single read per ID and slot suffices to reunite all supports. The number of pair IDs can grow with the column count. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Finset Contacts Substitute Branch
variable {F : Type} [Field F] {δ : ℝ}
open Substitute.Pool
namespace Labels
variable {W : Type} [DecidableEq F] {J K : Type*}
variable {p : Run F W J K}

namespace Layout
variable (h : 0 < δ) (l : Layout p δ)

include h l

theorem fits (i : J) :
    (count (p.arg i):ℝ)*(((p.left.pool i).n:ℝ)+1) ≤ p.localTime δ i := by
  let z := p.region i
  have m : count (p.arg i) ≤ z.N := l.labels i
  have n : (p.left.pool i).n ≤ 4*(z.c+1) := (l.shape.sides i).small
  have a : count (p.arg i)*((p.left.pool i).n+1) ≤ 5*areaAt z.a z.c z.d z.N := by
    apply (Nat.mul_le_mul m (show (p.left.pool i).n+1 ≤ 5*(z.c+1) by omega)).trans
    unfold areaAt
    nlinarith [Nat.zero_le (z.a*z.d)]
  have u : (count (p.arg i):ℝ)*(((p.left.pool i).n:ℝ)+1) ≤
      5*(areaAt z.a z.c z.d z.N:ℝ) := by exact_mod_cast a
  have e : (areaAt z.a z.c z.d z.N:ℝ) ≤ z.cost δ := (cover h z.localBox).2.1
  change _ ≤ 8000*z.cost δ
  linarith only [e,u,z.pos h]

theorem slots :
    Paid F p.arg (fun i => (p.left.pool i).n) (p.localTime δ) := by
  have g := (Force.Heavy.paid h p.heavy l.shape.works).mono (U:=p.localTime δ)
    (fun i => (p.region i).pass h (l.shape.panel i))
  exact ((Paid.input.pair (l.start.seq g)).seq l.prepare).fst.fst

theorem output :
    Paid F (fun i => (p.arg i,p.ans i)) p.val (p.localTime δ) := by
  have b : Budget (p.localTime δ) := fun i => (p.region i).own_pos h
  have v := Paid.input (F:=F) (a:=fun i => (p.arg i,p.ans i)) (T:=p.localTime δ)
  have a := v.fst.fst.fst.snd
  have o := (a.pair ((v.fst.seq (l.slots h)).pair v.snd.fst)).seq
    (paid_collect (fun i => count (p.arg i)) (fun i => (p.left.pool i).n)
      (fun i => (p.ans i).1) b (l.fits h))
  exact (v.snd.snd.fst.pair (v.snd.snd.snd.pair o)).congr (fun i => (l.out i).symm)

theorem handling : p.Handling δ := by
  have t : Budget (fun _ : K => (1:ℝ)) := fun _ => le_rfl
  have b : Budget (fun i => (p.region i).time δ) := fun i => (p.region i).time_pos h
  have v := Fixed.var (F:=F) (X:=Raw F W)
  refine ⟨l.start,l.prepare,l.output h,(fixed_terminal.paid _ t).congr l.tip,
    (v.fst.fst.fst.paid _ b).congr l.m,?_,?_,?_,?_,?_⟩
  · rw [l.kind]; exact v.fst.snd.fst.fst
  · rw [l.kind]; exact l.parent
  · rw [l.kind]; exact l.child
  · rw [l.emptyL]; exact (Fixed.bit false).empty
  · rw [l.emptyR]; exact (Fixed.bit false).empty

end Layout

/-! The single procedure returns normalized scalar, physical vector and mask. Both the two-gate selection and the solved payloads belong to the executed tables. -/
structure Correct (p : Run F W J K) (i : J) (v : Return F) : Prop where
  gate : Force.Heavy.Good (p.heavy i) (p.heavy i).run
  solved : Pool.Solved (p.left.pool i) (p.right.pool i) (p.table i) noneChosen noneChosen
    (p.left.get i) (p.right.get i) (p.ans i).1
  out : v = answer (count (p.arg i)) (p.left.pool i).n (p.ans i)

theorem Layout.program (h : 0 < δ) (l : Layout p δ) (w : Blank F W) :
    ∃ (c : Code F (Raw F W) (Return F)) (C : ℕ), ∀ i, ∃! y : Return F × ℕ,
      Returns c (p.arg i) y.1 y.2 ∧ Correct p i y.1 ∧
      (y.2:ℝ) ≤ C*target δ (p.region i).m (p.region i).N := by
  obtain ⟨c,C,b⟩ := Plan.program h l.shape (l.handling h) l.routes
    (nameBlank w).mem (nameBlank w).mem (.mem .bit)
    ((nameBlank w).pair (.mem .nil)) valBlank
  refine ⟨c,C,fun i => ?_⟩
  obtain ⟨y,⟨r,⟨g,s,d⟩,a⟩,_⟩ := b i
  refine ⟨y,⟨r,⟨g,?_,d.trans (l.out i)⟩,a⟩,fun z e => e.1.symm.trans r⟩
  have u := s.1
  rw [l.emptyL,l.emptyR] at u
  exact u

end Labels

end NR53.Recovery
