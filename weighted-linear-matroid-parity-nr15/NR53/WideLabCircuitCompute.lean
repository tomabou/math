import NR53.WideLabCircuitFlankRight

/-! The global row-side matrix action and its two input tables are charged as one rectangular multiplication. -/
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

section

namespace Desk
variable {a : X → Desk F} {i j : X → ℕ}

theorem fixed_active (u : Fixed F a) (v : Fixed F i) :
    Fixed F (fun x => (a x).active (i x)) :=
  (v.lt (fixed_width u)).both (fixed_marked u v)

theorem fixed_leaf (u : Fixed F a) (v : Fixed F i) :
    Fixed F (fun x => (a x).log.leaf (i x)) :=
  u.fst.fst.snd.snd.snd.get v

theorem fixed_trans (u : Fixed F a) (v : Fixed F i) (r : Fixed F j) :
    Fixed F (fun x => (a x).trans (i x) (j x)) := by
  let m := fixed_leaf u (fixed_item u v)
  let w := (fixed_active u v).both (r.lt (fixed_width u))
  let b := Fixed.by_test (r.eq v) (Fixed.lit (1:F)) (.lit 0)
  exact w.branch ((m.fst.snd.get r).branch
    ((m.fst.fst.snd.snd.get r).get v) b) b

end Desk

namespace Flank

theorem fixed_depth : Fixed F (depth (F:=F)) :=
  Fixed.right.fst.inc (.num 1)

theorem fixed_width : Fixed F (width (F:=F)) :=
  (Fixed.left.snd.fst).inc fixed_depth

theorem dense (u : 0 < δ) (a : J → Flank F) :
    Dense F (9/4+δ) (fun i => (a i).depth) (fun i => (a i).width) :=
  ⟨square_product F _ u,by linarith,fun _ => Nat.succ_pos _,fun _ => Nat.le_add_left ..⟩

theorem paid_left (a : J → Flank F) (u : 0 < δ) :
    Paid F a (fun i => (a i).left) (fun i => (a i).rate δ) := by
  let h := dense u a
  have b : Budget (fun i => (a i).rate δ) := h.limit
  let x := Fixed.var (F:=F) (X:=Flank F)
  let z := Fixed.var (F:=F) (X:=(Flank F × ℕ) × ℕ)
  let y := z.fst.fst
  let t := y.snd.snd.get z.fst.snd
  let r := y.snd.snd.get z.snd
  let k := x.snd.fst
  have l (i) : (a i).list.1 ≤ (a i).depth := Nat.le_succ _
  have p := fixed_depth.payRect k (Desk.fixed_trans y.fst.fst t r) a b
    (fun i => WideChoice.box (h.pos i) ((h.pos i).trans_le (h.box i)) h.gt.le
      le_rfl ((l i).trans (h.box i)))
  have q := k.payRect fixed_width (Flip.fixed_cell y.fst.snd t z.snd) a b
    (fun i => WideChoice.box (h.pos i) ((h.pos i).trans_le (h.box i)) h.gt.le
      (l i) le_rfl)
  exact ((((fixed_depth.paid a b).pair (k.paid a b)).pair (p.pair q)).pair
    (fixed_width.paid a b)).seq (WideChoice.multiply h.prod h.gt.le
      (fun i => (a i).panel) (fun i => (a i).width) h.pos h.box l)

end Flank

end

/-! The table of right corrections is built using a scan over roots. The final scatter reads the local result only on active, real columns. -/
namespace Refinement
variable {a : X → Refinement F} {i : X → ℕ}

theorem fixed_job (v : Fixed F a) (m : Fixed F i) :
    Fixed F (fun x => (a x).job (i x)) :=
  ((Desk.fixed_leaf v.fst.fst.fst m).pair v.fst.snd.fst).pair v.snd

theorem paid_all (a : J → Refinement F) (h : 0 < δ) (b : Budget T)
    (l : ∀ i, (a i).bills δ ≤ T i) :
    Paid F a (fun i => (a i).all) T := by
  let x := Fixed.var (F:=F) (X:=Refinement F)
  let u := Fixed.var (F:=F) (X:=Refinement F × ℕ)
  have m : 2 ≤ 9/4+δ := by linarith
  have z : Fixed F (fun _ : Refinement F => blankSheet (F:=F)) :=
    (Fixed.num 0).empty.pair (Fixed.lit 0).empty.empty.empty
  refine pay_steps (U:=fun i j => ((a i).job j).labor (9/4+δ))
    (v:=fun x j => (x.job j).sheet)
    b x.fst.fst.fst.fst.fst.snd.snd.fst z (fun _ _ _ => Tile.enough _ m _) l ?_
  exact ((fixed_job u.fst u.snd).paid _ (fun _ => Tile.enough _ m _)).seq (Tile.paid_sheet _ h)

theorem fixed_entry :
    Fixed F (fun v : ((Refinement F × Mem (Sheet F)) × ℕ) × ℕ =>
      v.1.1.1.entry v.1.1.2 v.1.2 v.2) := by
  let x := Fixed.var (F:=F) (X:=((Refinement F × Mem (Sheet F)) × ℕ) × ℕ)
  let u := x.fst.fst.fst
  let d := u.fst.fst.fst
  let g := Desk.fixed_item d x.snd
  let r := (u.snd.get x.fst.snd).get x.snd
  let y := Tile.fixed_get (fixed_job u g) (x.fst.fst.snd.get g) x.fst.snd x.snd
  exact (Desk.fixed_active d x.snd).branch (r.add y) r

theorem paid_output (a : J → Refinement F) (h : 0 < δ) (b : Budget T)
    (l : ∀ i, (a i).bills δ ≤ T i)
    (m : ∀ i, ((a i).1.list.1:ℝ) ≤ T i ∧ ((a i).1.source.1:ℝ) ≤ T i ∧
      ((a i).1.list.1:ℝ) * ((a i).1.source.1:ℝ) ≤ T i) :
    Paid F a (fun i => (a i).output) T := by
  let x := Paid.input (F:=F) (a:=a) (T:=T)
  let y := Fixed.var (F:=F) (X:=Refinement F × Mem (Sheet F))
  let r := x.fst.fst.snd
  have p : Paid F a (fun i => (a i).post) T :=
    (x.pair (paid_all a h b l)).seq
      (y.fst.fst.snd.fst.payRect y.fst.fst.fst.snd.fst fixed_entry _ b m)
  exact r.fst.pair (r.snd.fst.pair ((x.fst.snd.pair p).seq
    (Flip.paid_write _ b (fun i => (m i).1))))

end Refinement

end Ledger

end NR53.Wedge.Spin.Deferred
