import NR53.FrontTrace
import NR53.Dummy

/-! Static shared-pivot query. A single charged scan decides whether
some admissible set makes the two-border test nonsingular. -/
set_option autoImplicit false
namespace NR53.Front
section
open Finset Matrix Skew Skew.Hubs
variable {F U H : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} {E : R.Resolution}
  {x : Data F} {a : Desk F} {s : State F H (Fin n)} {i j : Fin n} {t : ℕ}

section

def detects (b : Book F) (z : Mem F) (i : ℕ) : Bool :=
  (b i).1 && !(decide (z i - (b i).2.2 * z (b i).2.1 = 0))

omit [Fintype U] in
theorem Stored.check {b : Book F} {L : Posted F (Fin n)} (d : Stored b L)
    (z : Mem F) (i : Fin n) :
    detects b z i.val = true ↔ L.used i ∧ (fun j : Fin n => z j) ⬝ᵥ L.v i ≠ 0 := by
  rw [detects,Bool.and_eq_true,d.flag,Bool.not_eq_true',decide_eq_false_iff_not]
  refine and_congr_right fun g => ?_
  obtain ⟨j,w,q⟩ := d.matchV i g
  rw [q,w,dotProduct_sub,dotProduct_smul,dot_axis,dot_axis,smul_eq_mul]

end

/-! Detect any response on the support of the source. A stored
direction has at most two nonzero entries, so testing every possible
output does not require rescanning the posted directions. -/
section

def single (F : Type) [Field F] (k : ℕ) : Mem F :=
  fun j => if j = k then 1 else 0

def flag (c : Mem F) (b : Book F) (i k : ℕ) :=
  !(decide (c k = 0)) && detects b (single F k) i

def flags (c : Mem F) (b : Book F) (i : ℕ) :=
  flag c b i i || flag c b i (b i).2.1

def anyGate (x : Data F) : Bool :=
  !(decide (bucket (fun _ => 0) (flags x.2.2.2 (scanAll x).1) x.1.1 0 = 0))

omit [Fintype U] in
theorem flagged {b : Book F} {L : Posted F (Fin n)} (d : Stored b L)
    (c : Mem F) (i k : Fin n) :
    flag c b i.val k.val = true ↔ c k.val ≠ 0 ∧ L.used i ∧ L.v i k ≠ 0 := by
  have w : (fun j : Fin n => single F k.val j.val) = axis F k := by
    ext j; by_cases q : j = k <;> simp [single,axis,q,Fin.val_inj]
  rw [flag,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,d.check,
    w,axis_dot]

omit [Fintype U] in
theorem flags_iff {b : Book F} {L : Posted F (Fin n)} (d : Stored b L)
    (c : Mem F) (i : Fin n) :
    flags c b i.val = true ↔ ∃ k : Fin n, c k.val ≠ 0 ∧ L.used i ∧ L.v i k ≠ 0 := by
  rw [flags,Bool.or_eq_true,flagged d c i i]
  by_cases u : L.used i
  · obtain ⟨j,e,q⟩ := d.matchV i u
    rw [e,flagged d c i j]
    constructor
    · rintro (h|h)
      · exact ⟨i,h⟩
      · exact ⟨j,h⟩
    · rintro ⟨k,y,h,o⟩
      by_cases a : k = i
      · subst k; exact Or.inl ⟨y,h,o⟩
      by_cases r : k = j
      · subst k; exact Or.inr ⟨y,h,o⟩
      exact (o (by simp [q,axis,a,r])).elim
  · constructor
    · rintro (⟨_,w,_⟩|y)
      · exact (u w).elim
      · rw [flag,Bool.and_eq_true,d.check] at y
        exact (u y.2.1).elim
    · rintro ⟨_,_,w,_⟩; exact (u w).elim

theorem any_iff [Fintype H] (d : InputOK R x) :
    anyGate x = true ↔ ∃ k, D.c k ≠ 0 ∧ ∃ T, R.success (axis F k) T := by
  obtain ⟨E⟩ := R.shared_pivot
  obtain ⟨s,y,h⟩ := sealed_scan d E
  rw [anyGate,Bool.not_eq_true',decide_eq_false_iff_not,d.length]
  change bucket _ _ n 0 ≠ 0 ↔ _
  rw [bucket_iff]
  constructor
  · rintro ⟨j,u,v,_⟩
    let i : Fin n := ⟨j,u⟩
    obtain ⟨k,w,b,m⟩ := (flags_iff y.dir x.2.2.2 i).mp v
    rw [d.input] at w
    exact ⟨k,w,(h.terminal _).mpr ⟨i,b,by rwa [axis_dot]⟩⟩
  · rintro ⟨k,w,l⟩
    obtain ⟨i,b,m⟩ := (h.terminal _).mp l
    rw [axis_dot] at m
    exact ⟨_,i.isLt,(flags_iff y.dir x.2.2.2 i).mpr ⟨k,by rwa [d.input],b,m⟩,rfl⟩

end

end

/-! A constant number of arithmetic and index operations per
direction after the static scan. -/
section
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*}

theorem flag_cost {c : X → Mem F} {b : X → Book F} {u v : X → ℕ}
    (w : Fixed F c) (d : Fixed F b) (e : Fixed F u) (r : Fixed F v) :
    Fixed F (fun x => flag (c x) (b x) (u x) (v x)) := by
  have a := d.get e
  have l := Fixed.by_test (e.eq r) (.lit 1) (.lit 0)
  have m := Fixed.by_test (a.snd.fst.eq r) (.lit 1) (.lit 0)
  exact (w.get r).isZero.neg.both
    (a.fst.both (l.sub (a.snd.snd.mul m)).isZero.neg)

theorem any_cost (x : I → Data F) {T : I → ℝ}
    (m : Budget T) (l : ∀ i, ((x i).1.1+1:ℝ)*((x i).1.2+1:ℝ) ≤ T i) :
    Paid F x (fun i => anyGate (x i)) T := by
  have u := Paid.input (F := F) (a := x) (T := T)
  have a := Fixed.var (F := F) (X := Data F × Desk F)
  have b := Fixed.var (F := F) (X := (Data F × Desk F) × ℕ)
  have v := b.fst.snd.fst.get b.snd
  have t {k : (Data F × Desk F) × ℕ → ℕ} (h : Fixed F k) :=
    flag_cost b.fst.fst.snd.snd.snd b.fst.snd.fst b.snd h
  have q := (u.pair (scan_paid _ m l)).seq (a.fst.fst.fst.bucket (.num 0)
    ((t b.snd).either (t v.snd.fst)) _ m (by
    intro i
    refine le_trans ?_ (l i)
    simp only
    nlinarith [Nat.cast_nonneg (α := ℝ) (x i).1.1,Nat.cast_nonneg (α := ℝ) (x i).1.2]))
  have z := Fixed.var (F := F) (X := Mem ℕ)
  exact q.thenFixed ((z.get (.num 0)).eq (.num 0)).neg m

end

end NR53.Front
