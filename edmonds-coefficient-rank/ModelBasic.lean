import ModelBackend

/-!
# Structural rules, control flow and scalar instructions

These constructors each supply a program and derive its bound from
`Code.run`. Explicit preconditions allow different invariants in branches.
-/

noncomputable section
set_option autoImplicit false
namespace BoundedRank
open scoped Classical
open Carrier

namespace Cert

variable {F X Y Z W ι κ : Type} [Field F] [Height F]
  [Carrier F X] [Carrier F Y] [Carrier F Z] [Carrier F W]
  {P : X → Prop} {a b c s t : ℕ}

section Structure

def id : Cert F P (fun x => x) 1 where
  lower A := ⟨.arg,
      fun _ => trivial,
      .arg,A.units _,by
    intro _ x _ u hu
    exact ⟨hu,A.units 1,Nat.zero_le _⟩⟩

def thenDo {Q : Y → Prop} {f : X → Y} {g : Y → Z}
    (h : Cert F P f a) (k : Cert F Q g b) (q : ∀ x, P x → Q (f x)) :
    Cert F P (fun x => g (f x)) (a+b+1) where
  lower A := ⟨.seq (h.lower A).code (k.lower A).code,
      fun e => ⟨(h.lower A).noField e,(k.lower A).noField e⟩,
      .seq (h.lower A).safe (k.lower A).safe,
      by
        rw [Nat.add_mul, Nat.add_mul]
        exact (Nat.add_le_add (h.lower A).work_le (k.lower A).work_le).trans (Nat.le_add_right _ _),by
    intro hc x hx u hu
    have r := (h.lower A).spec (by omega) x hx u hu
    have z := (k.lower A).spec (by omega) (f x) (q x hx) _ r.ok
    exact (r.follow z).weaken (by rw [Nat.add_mul, Nat.add_mul]; omega)⟩

def pair {f : X → Y} {g : X → Z} (h : Cert F P f a) (k : Cert F P g b) :
    Cert F P (fun x => (f x,g x)) (a+b+1) where
  lower A := ⟨.two (h.lower A).code (k.lower A).code .arg,
      fun e => ⟨(h.lower A).noField e,(k.lower A).noField e,trivial⟩,
      .two (h.lower A).safe (k.lower A).safe .arg,
      by
        rw [Nat.add_mul, Nat.add_mul]
        exact Nat.add_le_add (Nat.add_le_add (h.lower A).work_le (k.lower A).work_le) (A.units 1),by
    intro hc x hx u hu
    have r := (h.lower A).spec (by omega) x hx u hu
    have z := (k.lower A).spec (by omega) x hx u hu
    rw [Nat.add_mul,Nat.add_mul]
    exact (r.follow z).follow (Outcome.good_tick ⟨r.ok,z.ok⟩ (A.units 1))⟩

def fst {f : X → Y × Z} (h : Cert F P f a) :
    Cert F P (fun x => (f x).1) (a+1) where
  lower A := ⟨.seq (h.lower A).code .fst,
      fun e => ⟨(h.lower A).noField e,trivial⟩,
      .seq (h.lower A).safe .fst,
      by
        rw [Nat.add_mul]
        exact Nat.add_le_add (h.lower A).work_le (A.units 1),by
    intro hc x hx u hu
    have r := (h.lower A).spec (by omega) x hx u hu
    rw [Nat.add_mul]
    exact r.follow (Outcome.good_tick r.ok.1 (A.units 1))⟩

def snd {f : X → Y × Z} (h : Cert F P f a) :
    Cert F P (fun x => (f x).2) (a+1) where
  lower A := ⟨.seq (h.lower A).code .snd,
      fun e => ⟨(h.lower A).noField e,trivial⟩,
      .seq (h.lower A).safe .snd,
      by
        rw [Nat.add_mul]
        exact Nat.add_le_add (h.lower A).work_le (A.units 1),by
    intro hc x hx u hu
    have r := (h.lower A).spec (by omega) x hx u hu
    rw [Nat.add_mul]
    exact r.follow (Outcome.good_tick r.ok.2 (A.units 1))⟩

def some {f : X → Y} (h : Cert F P f a) :
    Cert F P (fun x => Option.some (f x)) (a+1) where
  lower A := ⟨.seq (h.lower A).code .present,
      fun e => ⟨(h.lower A).noField e,trivial⟩,
      .seq (h.lower A).safe .present,
      by
        rw [Nat.add_mul]
        exact Nat.add_le_add (h.lower A).work_le (A.units 1),by
    intro hc x hx u hu
    have r := (h.lower A).spec (by omega) x hx u hu
    rw [Nat.add_mul]
    exact r.follow (Outcome.good_tick r.ok (A.units 1))⟩

def none : Cert F P (fun _ => (Option.none : Option Y)) 1 where
  lower A := ⟨.absent,
      fun _ => trivial,
      .absent,A.units _,by
    intro _ x _ u _
    exact ⟨True.intro,A.units 1,Nat.zero_le _⟩⟩

def read [Index ι] {f : X → ι → Y} {g : X → ι} (h : Cert F P f a) (k : Cert F P g b) :
    Cert F P (fun x => f x (g x)) (a+b+1) where
  lower A := ⟨.two (h.lower A).code (k.lower A).code .read,
      fun e => ⟨(h.lower A).noField e,(k.lower A).noField e,trivial⟩,
      .two (h.lower A).safe (k.lower A).safe .read,
      by
        rw [Nat.add_mul, Nat.add_mul]
        exact Nat.add_le_add (Nat.add_le_add (h.lower A).work_le (k.lower A).work_le) (A.units 1),by
    intro hc x hx u hu
    have r := (h.lower A).spec (by omega) x hx u hu
    have z := (k.lower A).spec (by omega) x hx u hu
    rw [Nat.add_mul,Nat.add_mul]
    have e := (Carrier.index_iff A.repr _ _).mp z.ok
    refine (r.follow z).follow (Outcome.good_tick ?_ (A.units 1))
    change rel A.repr (f x (g x)) (((h.lower A).code.run u).value _)
    rw [e]
    exact r.ok _⟩

def getM [Index ι] [Index κ] {f : X → Matrix ι κ Y} {i : X → ι} {j : X → κ}
    (h : Cert F P f a) (hi : Cert F P i b) (hj : Cert F P j c) :
    Cert F P (fun x => f x (i x) (j x)) (a+b+c+1) where
  lower A := ⟨.three (h.lower A).code (hi.lower A).code (hj.lower A).code .getM,
      fun e => ⟨(h.lower A).noField e,(hi.lower A).noField e,(hj.lower A).noField e,trivial⟩,
      .three (h.lower A).safe (hi.lower A).safe (hj.lower A).safe .getM,
      by
        rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
        exact Nat.add_le_add (Nat.add_le_add
          (Nat.add_le_add (h.lower A).work_le (hi.lower A).work_le) (hj.lower A).work_le) (A.units 1),by
    intro hc x hx u hu
    have r := (h.lower A).spec (by omega) x hx u hu
    have ri := (hi.lower A).spec (by omega) x hx u hu
    have rj := (hj.lower A).spec (by omega) x hx u hu
    rw [Nat.add_mul,Nat.add_mul,Nat.add_mul]
    have ei := (Carrier.index_iff A.repr _ _).mp ri.ok
    have ej := (Carrier.index_iff A.repr _ _).mp rj.ok
    refine ((r.follow ri).follow rj).follow (Outcome.good_tick ?_ (A.units 1))
    change rel A.repr (f x (i x) (j x)) (((h.lower A).code.run u).value _ _)
    rw [ei,ej]
    exact r.ok _ _⟩

end Structure

section Control

def branch {f : X → Bool} {y z : X → Y} (h : Cert F P f a)
    (yes : Cert F (fun x => P x ∧ f x = true) y b)
    (no : Cert F (fun x => P x ∧ f x = false) z c) :
    Cert F P (fun x => if f x then y x else z x) (a+b+c+1) where
  lower A :=
    ⟨.branch (h.lower A).code (yes.lower A).code (no.lower A).code,
      fun e => ⟨(h.lower A).noField e,(yes.lower A).noField e,(no.lower A).noField e⟩,
      .branch (h.lower A).safe (yes.lower A).safe (no.lower A).safe,
      by
        rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
        exact Nat.add_le_add (Nat.add_le_add
          (Nat.add_le_add (h.lower A).work_le (yes.lower A).work_le) (no.lower A).work_le) (A.units 1),by
      intro hc x hx u hu
      have r := (h.lower A).spec (by omega) x hx u hu
      have e : f x = ((h.lower A).code.run u).value := r.ok
      rw [Code.run]
      rw [← e]
      have := A.positive
      cases q : f x with
      | true =>
        simp only [ite_true]
        have v := (yes.lower A).spec (by omega) x ⟨hx,q⟩ u hu
        exact ((r.follow v).pay 1).weaken (by simp only [Nat.add_mul,Nat.one_mul]; omega)
      | false =>
        simp only [Bool.false_eq_true,ite_false]
        have v := (no.lower A).spec (by omega) x ⟨hx,q⟩ u hu
        exact ((r.follow v).pay 1).weaken (by simp only [Nat.add_mul,Nat.one_mul]; omega)⟩

def optCase {f : X → Option Y} {y : X → Z} {z : X × Y → Z}
    (h : Cert F P f a)
    (no : Cert F (fun x => P x ∧ f x = Option.none) y b)
    (yes : Cert F (fun p : X × Y => P p.1 ∧ f p.1 = Option.some p.2) z c) :
    Cert F P (fun x => (f x).elim (y x) (fun v => z (x,v))) (a+b+c+1) where
  lower A :=
    ⟨.optCase (h.lower A).code (no.lower A).code (yes.lower A).code,
      fun e => ⟨(h.lower A).noField e,(no.lower A).noField e,(yes.lower A).noField e⟩,
      .optCase (h.lower A).safe (no.lower A).safe (yes.lower A).safe,
      by
        rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
        exact Nat.add_le_add (Nat.add_le_add
          (Nat.add_le_add (h.lower A).work_le (no.lower A).work_le) (yes.lower A).work_le) (A.units 1),by
      intro hc x hx u hu
      have r := (h.lower A).spec (by omega) x hx u hu
      have e : optRel (rel A.repr) (f x) ((h.lower A).code.run u).value := r.ok
      rw [Code.run]
      have := A.positive
      cases q : f x <;> cases l : ((h.lower A).code.run u).value <;>
        rw [q,l] at e
      · have v := (no.lower A).spec (by omega) x ⟨hx,q⟩ u hu
        exact ((r.follow v).pay 1).weaken (by simp only [Nat.add_mul,Nat.one_mul]; omega)
      · exact False.elim e
      · exact False.elim e
      · rename_i a' b'
        have v := (yes.lower A).spec (by omega) (x,a') ⟨hx,q⟩ (u,b') ⟨hu,e⟩
        exact ((r.follow v).pay 1).weaken (by simp only [Nat.add_mul,Nat.one_mul]; omega)⟩

end Control

section Indices
variable {n : ℕ}

def num (n : ℕ) : Cert F P (fun _ => n) (n+1) where
  lower A := ⟨.literal n,
      fun _ => trivial,
      .literal n,A.units _,by
    intro _ x _ u _
    exact ⟨rfl,A.units _,Nat.zero_le _⟩⟩

def fin (i : Fin n) : Cert F P (fun _ => i) (n+1) where
  lower A := ⟨.index i,
      fun _ => trivial,
      .index i,A.units _,by
    intro _ x _ u _
    exact ⟨rfl,A.units _,Nat.zero_le _⟩⟩

def bool (b : Bool) : Cert F P (fun _ => b) 1 where
  lower A := ⟨.bit b,
      fun _ => trivial,
      .bit b,A.units _,by
    intro _ x _ u _
    exact ⟨rfl,A.units _,Nat.zero_le _⟩⟩

def val {f : X → Fin n} (h : Cert F P f a) : Cert F P (fun x => (f x).val) (a+1) where
  lower A := ⟨.seq (h.lower A).code .val,
      fun e => ⟨(h.lower A).noField e,trivial⟩,
      .seq (h.lower A).safe .val,
      by
        rw [Nat.add_mul]
        exact Nat.add_le_add (h.lower A).work_le (A.units 1),by
    intro hc x hx u hu
    have r := (h.lower A).spec (by omega) x hx u hu
    rw [Nat.add_mul]
    exact r.follow (Outcome.good_tick (congrArg Fin.val r.ok) (A.units 1))⟩

variable {f g : X → ℕ}

def natBin (h : Cert F P f a) (k : Cert F P g b) (op : NumOp) :
    Cert F P (fun x => op.apply (f x) (g x)) (a+b+1) where
  lower A := ⟨.two (h.lower A).code (k.lower A).code (.num op),
      fun e => ⟨(h.lower A).noField e,(k.lower A).noField e,trivial⟩,
      .two (h.lower A).safe (k.lower A).safe (.num op),
      by
        rw [Nat.add_mul, Nat.add_mul]
        exact Nat.add_le_add (Nat.add_le_add (h.lower A).work_le (k.lower A).work_le) (A.units 1),by
    intro hc x hx u hu
    have r := (h.lower A).spec (by omega) x hx u hu
    have z := (k.lower A).spec (by omega) x hx u hu
    rw [Nat.add_mul,Nat.add_mul]
    exact (r.follow z).follow (Outcome.good_tick (congrArg₂ op.apply r.ok z.ok) (A.units 1))⟩

def plus (h : Cert F P f a) (k : Cert F P g b) :
    Cert F P (fun x => f x + g x) (a+b+1) := h.natBin k .plus

def minus (h : Cert F P f a) (k : Cert F P g b) :
    Cert F P (fun x => f x - g x) (a+b+1) := h.natBin k .minus

def compareNat (h : Cert F P f a) (k : Cert F P g b) (op : CmpOp) :
    Cert F P (fun x => op.apply (f x) (g x)) (a+b+1) where
  lower A := ⟨.two (h.lower A).code (k.lower A).code (.cmp op),
      fun e => ⟨(h.lower A).noField e,(k.lower A).noField e,trivial⟩,
      .two (h.lower A).safe (k.lower A).safe (.cmp op),
      by
        rw [Nat.add_mul, Nat.add_mul]
        exact Nat.add_le_add (Nat.add_le_add (h.lower A).work_le (k.lower A).work_le) (A.units 1),by
    intro hc x hx u hu
    have r := (h.lower A).spec (by omega) x hx u hu
    have z := (k.lower A).spec (by omega) x hx u hu
    rw [Nat.add_mul,Nat.add_mul]
    exact (r.follow z).follow (Outcome.good_tick (congrArg₂ op.apply r.ok z.ok) (A.units 1))⟩

def lt (h : Cert F P f a) (k : Cert F P g b) :
    Cert F P (fun x => decide (f x < g x)) (a+b+1) := h.compareNat k .lt

def eqN (h : Cert F P f a) (k : Cert F P g b) :
    Cert F P (fun x => decide (f x = g x)) (a+b+1) := h.compareNat k .eqN

def eqI [Index ι] [DecidableEq ι] {f g : X → ι}
    (h : Cert F P f a) (k : Cert F P g b) :
    Cert F P (fun x => decide (f x = g x)) (a+b+Index.width ι+1) where
  lower A := ⟨.two (h.lower A).code (k.lower A).code .eqIndex,
      fun e => ⟨(h.lower A).noField e,(k.lower A).noField e,trivial⟩,
      .two (h.lower A).safe (k.lower A).safe .eqIndex,
      by
        rw [Nat.add_assoc (a+b),Nat.add_mul,Nat.add_mul]
        exact Nat.add_le_add (Nat.add_le_add (h.lower A).work_le (k.lower A).work_le) (A.units (Index.width ι+1)),by
    intro hc x hx u hu
    have r := (h.lower A).spec (by omega) x hx u hu
    have z := (k.lower A).spec (by omega) x hx u hu
    have e := (Carrier.index_iff A.repr _ _).mp r.ok
    have d := (Carrier.index_iff A.repr _ _).mp z.ok
    rw [Nat.add_assoc (a+b), Nat.add_mul,Nat.add_mul]
    obtain ⟨ok,tm,pk⟩ := Layout.compare_ok (Index.layout (ι := ι))
      (((h.lower A).code.run u).value) (((k.lower A).code.run u).value)
    refine (r.follow z).follow ⟨?_, (Nat.succ_le_succ tm).trans (A.units _),
      pk.le.trans (Nat.zero_le _)⟩
    rw [e,d]
    exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans ok.symm)⟩

end Indices

section FieldArithmetic

def zero : Cert F P (fun _ => (0 : F)) 1 where
  lower A := ⟨.closed A.zero,
      fun e => e.zero,
      .closed A.zero_safe,by rw [Nat.one_mul]; exact A.zero_work,by
    intro _ x _ u _
    rw [Nat.one_mul]
    exact A.zero_ok⟩

def one : Cert F P (fun _ => (1 : F)) 1 where
  lower A := ⟨.closed A.one,
      fun e => e.one,
      .closed A.one_safe,by rw [Nat.one_mul]; exact A.one_work,by
    intro _ x _ u _
    rw [Nat.one_mul]
    exact A.one_ok⟩

variable {f g : X → F}

def isZero (h : Cert F P f a) (hf : ∀ x, P x → ht (f x) ≤ s) :
    Cert F P (fun x => decide (f x = 0)) (a+s+1) where
  lower A := ⟨.seq (h.lower A).code A.test,
      fun e => ⟨(h.lower A).noField e,e.test⟩,
      .seq (h.lower A).safe A.test_safe,
      by
        simp only [Code.work,Nat.add_mul,Nat.one_mul]
        have := (h.lower A).work_le
        have := A.test_work
        omega,by
    intro hc x hx u hu
    have r := (h.lower A).spec (by omega) x hx u hu
    have z := A.test_ok r.ok ((hf x hx).trans (by omega))
    exact (r.follow z).weaken (by simp only [Nat.add_mul,Nat.one_mul]; omega)⟩

def un (h : Cert F P f a) (hf : ∀ x, P x → ht (f x) ≤ s) (op : UnOp) :
    Cert F P (fun x => op.apply (f x)) (a+s+1) where
  lower A := ⟨.seq (h.lower A).code (A.unary op),
      fun e => ⟨(h.lower A).noField e,e.unary op⟩,
      .seq (h.lower A).safe (A.unary_safe op),
      by
        simp only [Code.work,Nat.add_mul,Nat.one_mul]
        have := (h.lower A).work_le
        have := A.unary_work op
        omega,by
    intro hc x hx u hu
    have r := (h.lower A).spec (by omega) x hx u hu
    have z := A.unary_ok op r.ok ((hf x hx).trans (by omega))
    exact (r.follow z).weaken (by simp only [Nat.add_mul,Nat.one_mul]; omega)⟩

def neg (h : Cert F P f a) (hf : ∀ x, P x → ht (f x) ≤ s) :
    Cert F P (fun x => -f x) (a+s+1) := h.un hf .neg

def inv (h : Cert F P f a) (hf : ∀ x, P x → ht (f x) ≤ s) :
    Cert F P (fun x => (f x)⁻¹) (a+s+1) := h.un hf .inv

def bin (h : Cert F P f a) (k : Cert F P g b)
    (hf : ∀ x, P x → ht (f x) ≤ s) (hg : ∀ x, P x → ht (g x) ≤ t) (op : BinOp) :
    Cert F P (fun x => op.apply (f x) (g x)) (a+b+s+t+1) where
  lower A := ⟨.two (h.lower A).code (k.lower A).code (A.binary op),
      fun e => ⟨(h.lower A).noField e,(k.lower A).noField e,e.binary op⟩,
      .two (h.lower A).safe (k.lower A).safe (A.binary_safe op),
      by
        simp only [Code.work,Nat.add_mul,Nat.one_mul]
        have := (h.lower A).work_le
        have := (k.lower A).work_le
        have := A.binary_work op
        omega,by
    intro hc x hx u hu
    have r := (h.lower A).spec (by omega) x hx u hu
    have z := (k.lower A).spec (by omega) x hx u hu
    have d : ht (op.apply (f x) (g x)) ≤ ht (f x) + ht (g x) + 1 := by
      cases op with
      | add => exact ht_add _ _
      | sub => exact ht_sub _ _
      | mul => exact (ht_mul _ _).trans (Nat.le_succ _)
      | div => exact (ht_div _ _).trans (Nat.le_succ _)
    have hf' := hf x hx
    have hg' := hg x hx
    have w := A.binary_ok op r.ok z.ok (by omega) (by omega) (by omega)
    exact ((r.follow z).follow w).weaken (by simp only [Nat.add_mul,Nat.one_mul]; omega)⟩

def add (h : Cert F P f a) (k : Cert F P g b)
    (hf : ∀ x, P x → ht (f x) ≤ s) (hg : ∀ x, P x → ht (g x) ≤ t) :
    Cert F P (fun x => f x + g x) (a+b+s+t+1) := h.bin k hf hg .add

def sub (h : Cert F P f a) (k : Cert F P g b)
    (hf : ∀ x, P x → ht (f x) ≤ s) (hg : ∀ x, P x → ht (g x) ≤ t) :
    Cert F P (fun x => f x - g x) (a+b+s+t+1) := h.bin k hf hg .sub

def mul (h : Cert F P f a) (k : Cert F P g b)
    (hf : ∀ x, P x → ht (f x) ≤ s) (hg : ∀ x, P x → ht (g x) ≤ t) :
    Cert F P (fun x => f x * g x) (a+b+s+t+1) := h.bin k hf hg .mul

def div (h : Cert F P f a) (k : Cert F P g b)
    (hf : ∀ x, P x → ht (f x) ≤ s) (hg : ∀ x, P x → ht (g x) ≤ t) :
    Cert F P (fun x => f x / g x) (a+b+s+t+1) := h.bin k hf hg .div

end FieldArithmetic
end Cert
end BoundedRank
