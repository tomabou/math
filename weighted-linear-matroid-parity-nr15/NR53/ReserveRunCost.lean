import NR53.ReservePull
import NR53.ReserveHubs

/-! Reads of the passive name and parent direction and a pressure merge cost at most a constant times the depth bound. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j r s t l h : ℕ}
open Front
variable {d : Ids} {f : ℕ → ℕ}
variable {x : I → X} {p₁ : X → Pane F} {q₁ : X → Index} {y₁ : X → Stick F}
  {k₁ i₁ j₁ : X → ℕ} {a₁ : X → Reply}
variable {o₁ : X → Log F} {x₁ : X → Data F} {d₁ : X → Ids}
  {r₁ : X → Dir} {v₁ : X → Union.Links} {w₁ : X → Header}
variable {B : I → Data F} {R : I → Dir} {K J N P : I → ℕ} {D : I → Ids}
  {Y : I → Stick F} {O : I → Log F} {Q : I → Index}

theorem paid_key (b : Paid F x B T) (r : Paid F x R T)
    (u : Paid F x K T) (i : Paid F x N T) (t : Budget T)
    (e : ∀ j, (K j:ℝ) ≤ T j) :
    Paid F x (fun j => keyAt (B j) (R j) (K j) (N j)) T :=
  Union.paid_find r.fst u ((b.snd.fst.pair i).thenFixed (Fixed.left.get Fixed.right) t) t e

theorem paid_header (b : Paid F x B T) (r : Paid F x R T)
    (u : Paid F x K T) (i : Paid F x N T) (t : Budget T)
    (e : ∀ j, (K j:ℝ) ≤ T j) :
    Paid F x (fun j => header (B j) (R j) (K j) (N j)) T :=
  (r.pair (paid_key b r u i t e)).thenFixed (fixed_atKey Fixed.left Fixed.right) t

theorem paid_pull (b : Paid F x B T) (r : Paid F x R T)
    (u : Paid F x K T) (i : Paid F x N T) (j : Paid F x J T) (t : Budget T)
    (e : ∀ j, (K j:ℝ) ≤ T j) :
    Paid F x (fun l => pullDir (B l) (R l) (K l) (N l) (J l)) T := by
  have a := (b.snd.fst.pair j).thenFixed (Fixed.left.get Fixed.right) t
  have z := (b.snd.fst.pair i).thenFixed (Fixed.left.get Fixed.right) t
  have l := Union.paid_merge r.fst u a z t e
  exact (r.pair (l.pair (paid_key b r u j t e))).thenFixed
    (fixed_retitle Fixed.left Fixed.right.fst Fixed.right.snd) t

/-! An arbitrary charged score is computed once per list entry. The accumulator stores the winning name and the support list. -/
theorem fixed_reply : Fixed F (fun _ : X => (((0,0),0,fun _ => 0) : Reply)) :=
  ((Fixed.num 0).pair (.num 0)).pair ((Fixed.num 0).pair (Fixed.num 0).empty)

theorem paid_sweep {f : I → ℕ → ℕ} {U : I → ℝ} (t : Budget T) (g : Budget U)
    (d : Paid F x D T) (e : ∀ j, ((D j).1:ℝ)*U j ≤ T j)
    (v : Paid F (fun j : I × ℕ => (x j.1,j.2))
      (fun j => f j.1 j.2) (fun j => U j.1)) :
    Paid F x (fun j => sweep (D j) (f j)) T := by
  apply Tape.paid_fold (f:=fun i a j => record a j (f i j))
    t g d (fixed_reply.paid x t) e
  let J := I × Reply × ℕ
  have a := Paid.input (F:=F) (T:=fun j : J => U j.1)
    (a:=fun j : J => (x j.1,j.2.1,j.2.2))
  have u := (a.fst.pair a.snd.snd).seq (v.pull (fun j : J => (j.1,j.2.2)))
  exact (a.snd.pair u).thenFixed (fixed_record Fixed.left.fst Fixed.left.snd Fixed.right)
    (fun j => g j.1)

theorem paid_tabs (b : Paid F x B T) (d : Paid F x D T)
    (t : Budget T) (e : ∀ j, ((D j).1:ℝ) ≤ T j) :
    Paid F x (fun j => hubs (B j) (D j)) T := by
  apply (b.pair d).seq
  have z := Fixed.var (F:=F) (X:=Data F × Ids)
  have a := Fixed.var (F:=F) (X:=(Data F × Ids) × ℕ)
  have i := (a.fst.snd.snd.get a.snd).dec (.num 1)
  exact Paid.input.snd.fst.pair
    (z.snd.fst.payTab (.num 0) (a.fst.fst.snd.fst.get i) _ t e)

end NR53.Reserve
