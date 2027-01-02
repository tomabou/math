import NR53.PackResult
import NR53.MaskedMinimum

/-! The singleton coverage and row hypotheses follow from the physical chart and the surviving gates. The original tip array suffices. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Packing
open Matrix Finset
variable {F : Type} [Field F] [DecidableEq F]
open Rack Recovery Recovery.Book
open NR53.Interval Front Ordinary
open Skew Skew.Hubs Wedge Wedge.Recover
open Recovery.Extract Substitute.Pool
universe u
variable {δ : ℝ} {k : ℕ}
variable {r p h n : ℕ} {E : Mat F r p} {P : NR53.Prices r h} {w : Fin p → ℤ}
  {s : Answer} {f : Mem ℕ} {x : Data F} {U H : Type} {D : Skew.Family F (Fin n) U}
  {R : Hubs D H} {g : Fin n → Prop} {m : Fin n → Fin n}
  {b : ↥(chosen r s.2) → Fin n}

section

def recount (n : ℕ) (x : Data F) : Data F := ((n,x.1.2),x.2)

theorem assigned (j : EndGraph R x g m)
    (inj : Function.Injective b) (same : ∀ i, (∃ k, b k = i) ↔ ∃ k, g k ∧ m k = i)
    (row : ∀ i, (b i).val < x.1.2) (u : ∀ i, f i.val.val = (b i).val) :
    SingleRows x ∧ Assignment (base (recount n x)) b f := by
  have v := j.view.length
  subst n
  refine ⟨?_,inj,?_,u⟩
  · intro i t
    obtain ⟨k,rfl⟩ := (same i).mpr ((j.loose i).mp t)
    exact row k
  · intro (i : Fin x.1.1)
    change (base x).unitTest i.val = true ↔ ∃ k, b k = i
    rw [single (x:=x) i,j.loose,same]

end

/-! Turn a labelled terminal display into a raw command with its complete interpretation. There is no assumed permutation or root extraction table. -/
section
variable {V : Mem ℤ} {Y : Drive F} {A : Form F (Fin n → F)} {Q : H → Tagged F (Fin n) (Fin p)}
  {cost : Fin p → ℤ} {L : H → Set (Fin p)}
  {z : Region} {a : Mem Pointer} {B : Recovery.Book F} {c : ℕ × ℕ × Bool} {t : ℕ}

abbrev reg (p t : ℕ) (Y : Drive F) (a : Mem Pointer) (B : Recovery.Book F) : Register F :=
  ((t,p),Y.1.2,a,B)

def orders (p t : ℕ) (Y : Drive F) (a : Mem Pointer) (B : Recovery.Book F)
    (r : ℕ) (s : Answer) (f : Mem ℕ) (c : ℕ × ℕ × Bool) : Command F :=
  (litData Y,reg p t Y a B,(r,s,f),c)

theorem certify [Fintype U] (j : EndGraph R (litData Y) g m)
    (sl : sparse R (litData Y)) (d : Function.Injective R.tip)
    (inj : Function.Injective b) (same : ∀ i, (∃ k, b k = i) ↔ ∃ k, g k ∧ m k = i)
    (row : ∀ i, (b i).val < (litData Y).1.2) (u : ∀ i, f i.val.val = (b i).val)
    (pr : Groups.Prices R (others R g) (evalAt n Y.1.2) (Front.paint n Y) A Q cost L)
    (wt : Faithful E w P (chosen p s.1) (chosen r s.2) R (others R g) b
      (evalAt n Y.1.2) (Front.paint n Y) A Q cost)
    (br : Branches.{u} (base (recount n (litData Y))) (litData Y).2.2.1
      (reg p t Y a B) z R (others R g) (evalAt n Y.1.2) (Front.paint n Y) Q) :
    Sound.{u} (orders p t Y a B r s f c) z E w P := by
  obtain ⟨h₁,h₂⟩ := assigned j inj same row u
  have l := j.view.length
  subst n
  have v := ready j sl d
  refine ⟨U,H,‹Fintype U›,D,R,others R g,v,b,evalAt _ Y.1.2,Front.paint _ Y,A,Q,cost,L,
    shown j h₁,fun _ => rfl,?_,pr,h₂,wt,br⟩
  intro (i : Fin (litData Y).1.1)
  change Front.paint _ Y i = sign ((base (litData Y)).row i.val)
  rw [role (x:=litData Y) i]
  rfl

/-! A nonempty live singleton set implies positive dimension. Explicit dimension envelopes are enough for every W.7 tier. -/
theorem permitted (j : EndGraph R (litData Y) g m)
    (sl : sparse R (litData Y)) (d : Function.Injective R.tip)
    (inj : Function.Injective b) (same : ∀ i, (∃ k, b k = i) ↔ ∃ k, g k ∧ m k = i)
    (row : ∀ i, (b i).val < (litData Y).1.2) (u : ∀ i, f i.val.val = (b i).val)
    (pos : (Substitute.Pool.chosen r s.2).Nonempty)
    (bound : 5*(litData Y).1.2 ≤ c.1^12) :
    Extract.Allowed (dispatch (orders p t Y a B r s f c)) (13*n) := by
  obtain ⟨h₁,h₂⟩ := assigned j inj same row u
  have l := j.view.length
  subst n
  obtain ⟨upper,_,width⟩ := dimensions j sl d h₁
  refine ⟨?_,upper.trans bound,width⟩
  obtain ⟨q,_⟩ := (ready j sl d).assignment (I:=Substitute.Pool.chosen r s.2) h₂ (litData Y).2.2.1
  obtain ⟨i,v⟩ := pos
  exact (q ⟨i,v⟩).val.pos

end

end NR53.Packing
