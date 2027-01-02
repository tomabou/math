import NR53.WideLabPullRight
import NR53.WideLabPullSeries
import NR53.WideLabCircuitLanes
import NR53.WideLabCircuitCompute

/-! Cost of the right product for arbitrary test rows. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
open scoped Classical
namespace Ledger
variable {F : Type} [Field F] [DecidableEq F]
  {n m : ℕ} {L S : Set (Fin n)} {p s : Fin n → ℤ} {a b i j : Fin n}
  {M : (Fin n → F) ≃ₗ[F] (Fin n → F)}
  {A Z : Form F (Fin n → F)} {G : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r t ℓ : ℕ} {l : ℤ} {u : Ids}
  {Y X : Type} {J : Type*} {T : J → ℝ}
open Branched
variable {α : Addresses} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m} {σ : Fin m → Bool}
variable {o : Order F} {v : Log F} {w : J → Order F}
variable {V : Type} [Fintype V] {g : V} {b₀ : ℕ}
variable {B : Base V n} {D : V → Act F n} {k : ℕ}
open Crop
variable {c : Upper (Fin m)} {β : Spin.Structure (Fin m)}
  {ρ φ ψ : Fin m → Fin m} {π χ τ χ₁ : Fin m → ℤ} {H : Form F (Fin m → F)}
  {c' : Upper (Fin t)} {ρ' : Fin t → Fin t} {π' χ' : Fin t → ℤ}
variable {D' : V → Act F n} {Z₀ W : List (Fin m)}
variable {i₀ j₀ a₀ b₀ : Fin m} {d₁ : Act F n} {d₂ : Act F m}
open Wedge.Recover
variable [DecidableEq V]
variable {p₁ : ℕ} {τ₀ : Fin n → Fin p₁ → Prop} {P : V → Tagged F (Fin n) (Fin p₁)}
  {π₀ : Fin n → ℤ} {γ : V → Spin.Structure (Fin n)}
  {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {Γ : V → Spin.Structure (Fin m)}
  {U₀ : V → Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {δ₀ : V → Act F m} {j₁ : V → Fin m}
local notation "Op" => Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)
variable {r₀ : Bool} {a₁ : Upper (Fin m)} {l₀ l₁ : List V} {I₀ I₁ : Set V}
  {Q Q' : FamilyOut F (Fin m)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
variable {a₂ : Spin.Structure (Fin m)} {S₀ S₁ : Finset V}
  {π₁ χ₂ p₂ s₂ : Fin m → ℤ}
variable {z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀}
open Branched.Rescan.Period Front Phys Phys.Bands.Level Packing Recovery
open NR53.Wedge.Spin.Deferred.Blocks
variable {x₀ : Window F} {X₀ : J → Window F}
variable {d : Desk F} {w₀ : J → Desk F}
variable {stack : IndexStack F} {R : Region} {ν : V → R.H} {d₀ : V → ℕ}
  {x : Cabinet F} {C : Matrix (Fin n) (Fin n) F}
  {root : Fin n → Fin n} {D₀ H₀ : ℕ}
open Circuit
variable {o₁ : Bool} {board : Flip.Board F} {i₁ j₂ : ℕ}
open Elim
variable {M₀ : Form F (Fin (span n) → F)} {y₁ y₂ : Fin (span n)}
variable {y₀ : Flank F} {u₀ : Refinement F} {Y₁ : J → Flank F}
  {a₀ : J → Refinement F} {δ : ℝ}
namespace Pull
variable {b₁ : ℕ} {rows : Grid F} {r₁ : Dual F (Fin (span n) → F)}
  {f₁ : Dual F (Fin m → F)} {u₁ : Shift F}
open Replace Replace.Passage
variable {E : (Fin n → F) ≃ₗ[F] (Fin n → F)}
  {M₁ : (Fin n → F) →ₗ[F] (Fin n → F)} {u₂ : Factors F}
  {mp : Hand.Mix F} {a₃ : Ids}
open Branched.Rescan.Period.Hidden
variable {W₀ : Fin n → Fin n → F} {R₁ : Reduce.Peel.State F} {η N : ℕ}
  {a₄ : Tables} {board₀ : Flip.Board F} {X₁ : Type} [Fintype X₁]
  {τ₁ : Reprice.Task X₁ n}

theorem paid_right (e : 0 < δ) (a : J → Feed F × Grid F)
    (p : ∀ i, 0 < Passage.size (a i).1) :
    Paid F a (fun i => right (a i).1 (a i).2) (fun i => Passage.labor δ (a i).1) := by
  let x := fun i => (a i).1
  have h := dense e x p
  have b : Budget (fun i => Passage.labor δ (x i)) := h.limit
  have y := Fixed.var (F:=F) (X:=Feed F)
  have z := Fixed.var (F:=F) (X:=(Feed F × ℕ) × ℕ)
  have a₁ := z.fst.fst
  have c := y.fst.fst.fst
  have t := Fixed.var (F:=F) (X:=((Feed F × Grid F) × ℕ) × ℕ)
  have u := t.fst.fst
  have l := (Fixed.left.seq fixed_size).payRect
    (Fixed.left.seq c)
    ((u.snd.get t.fst.snd).get (u.fst.fst.fst.snd.fst.get t.snd).fst) a b
    (fun i => WideChoice.box (p i) ((p i).trans_le (h.box i)) h.gt.le le_rfl
      ((Nat.le_add_right _ _).trans (h.box i)))
  have m := c.payRect fixed_width
    ((a₁.fst.fst.snd.snd.fst.get z.fst.snd).get z.snd) x b
    (fun i => WideChoice.box (p i) ((p i).trans_le (h.box i)) h.gt.le
      (Nat.le_add_right _ _) le_rfl)
  have g := Paid.input (F:=F) (a:=a) (T:=fun i => Passage.labor δ (x i))
  have r := (((g.fst.seq ((fixed_size.paid x b).pair (c.paid x b))).pair
    (l.pair (g.fst.seq m))).pair (g.fst.seq (fixed_width.paid x b))).seq
    (WideChoice.multiply h.prod h.gt.le (fun i => catchJob (x i) (a i).2) _
      p h.box (fun i => Nat.le_add_right _ _))
  have s := Fixed.var (F:=F) (X:=((Feed F × Grid F × Grid F) × ℕ) × ℕ)
  have f := ((s.fst.fst.snd.fst.get s.fst.snd).get s.snd).add
    ((s.fst.fst.snd.snd.get s.fst.snd).get s.snd)
  exact (g.fst.pair (g.snd.pair r)).seq ((Fixed.left.seq fixed_size).payRect
    (Fixed.left.seq fixed_width) f _ b h.panel)

/-! Apply the two-by-two corrections as scalar operations after the product. -/
def ArrayCost (b n : ℕ) (t : ℝ) := (b:ℝ) ≤ t ∧ (n:ℝ) ≤ t ∧ (b:ℝ)*n ≤ t

abbrev Last (F : Type) := Hand.Print F × ℕ × Grid F

theorem paid_reduce (a : J → Last F) (b : Budget T)
    (v : ∀ i, ArrayCost (a i).2.1 (a i).1.1.2.1 (T i)) :
    Paid F a (fun i => reduce (a i).1 (a i).2.1 (a i).2.2) T := by
  let x := Fixed.var (F:=F) (X:=Last F)
  let t := Fixed.var (F:=F) (X:=(Last F × ℕ) × ℕ)
  let y := t.fst.fst
  let z := y.fst.snd.fst.get t.snd
  let g := y.snd.snd.get t.fst.snd
  exact x.snd.fst.payRect x.fst.fst.snd.fst ((z.snd.fst.mul (g.get t.snd)).add
    (z.snd.snd.mul (g.get z.fst))) a b v

theorem paid_last (a : J → Last F) (e : 0 < δ) (b : Budget T)
    (v : ∀ i, ArrayCost (a i).2.1 (a i).1.1.2.1 (T i))
    (p : ∀ i, 0 < Passage.size (tryRows (a i).1 (a i).2.1))
    (l : ∀ i, Passage.labor δ (tryRows (a i).1 (a i).2.1) ≤ T i) :
    Paid F a (fun i => last (a i).1 (a i).2.1 (a i).2.2) T := by
  have y := Paid.input (F:=F) (a:=a) (T:=T)
  have q := y.fst.fst.pair (y.snd.fst.pair ((Fixed.num 0).empty.paid a b))
  have r := (q.pair y.snd.snd).seq ((paid_right e _ p).mono l)
  exact (y.fst.pair (y.snd.fst.pair r)).seq (paid_reduce _ b v)

/-! Paid scalar gather and shift tables for the contact form. -/
abbrev PileRows (F : Type) := Desk F × ℕ × Grid F

theorem paid_gather (a : J → PileRows F) (b : Budget T)
    (w : ∀ i, ArrayCost (a i).2.1 (span (a i).1.width) (T i)) :
    Paid F a (fun i => gather (a i).1 (a i).2.1 (a i).2.2) T := by
  let x := Fixed.var (F:=F) (X:=PileRows F)
  let y := Fixed.var (F:=F) (X:=(PileRows F × ℕ) × ℕ)
  let d := y.fst.fst.fst
  let u := (y.snd.lt (Desk.fixed_width d)).both (fixed_visible (Desk.fixed_screen d) y.snd)
  let v := (y.fst.fst.snd.snd.get y.fst.snd).get (d.fst.fst.fst.snd.snd.get y.snd)
  exact x.snd.fst.payRect (Desk.fixed_span x.fst) (u.branch v (.lit 0)) _ b w

theorem paid_send (a : J → Shift F × ℕ × Grid F) (b : Budget T)
    (w : ∀ i, ArrayCost (a i).2.1 (a i).1.1.1 (T i)) :
    Paid F a (fun i => send (a i).2.1 (a i).1 (a i).2.2) T := by
  let X := Shift F × ℕ × Grid F
  let x := Fixed.var (F:=F) (X:=X)
  let y := Fixed.var (F:=F) (X:=(X × ℕ) × ℕ)
  let z := y.fst.fst.fst.snd
  let v := (y.fst.fst.snd.snd.get y.fst.snd).get (z.snd.get y.snd)
  exact x.snd.fst.payRect x.fst.fst.fst ((z.fst.get y.snd).branch (.lit 0) v) _ b w

/-! Disjoint right products can be returned without writing an intermediate board. -/
theorem fixed_blank {x : X → Desk F} (p : Fixed F x) :
    Fixed F (fun i => blankBoard (F:=F) (x i).width) :=
  (Desk.fixed_span p).pair ((Fixed.bit false).empty.pair (Fixed.lit 0).empty.empty)

theorem paid_slide (o : Bool) (a : J → PileRows F) (b : Budget T)
    (w : ∀ i, ArrayCost (a i).2.1 (span (a i).1.width) (T i)) :
    Paid F a (fun i => slide o (a i).1 (a i).2.1 (a i).2.2) T := by
  have v := Paid.input (F:=F) (a:=a) (T:=T)
  have y := (v.fst.pair ((fixed_blank Fixed.left).paid a b)).seq
    (Desk.pay_shift o _ b (fun i => (w i).2.1))
  exact (y.pair v.snd).seq (paid_send _ b w)

theorem paid_post (a : J → Refinement F) (h : 0 < δ) (b : Budget T)
    (l : ∀ i, (a i).bills δ ≤ T i)
    (m : ∀ i, ArrayCost (a i).1.list.1 (a i).1.source.1 (T i)) :
    Paid F a (fun i => (a i).post) T := by
  let y := Fixed.var (F:=F) (X:=Refinement F × Mem (Ledger.Sheet F))
  exact (Paid.input.pair (Refinement.paid_all a h b l)).seq
    (y.fst.fst.snd.fst.payRect y.fst.fst.fst.snd.fst Refinement.fixed_entry _ b m)

end Pull
end Ledger

end NR53.Wedge.Spin.Deferred
