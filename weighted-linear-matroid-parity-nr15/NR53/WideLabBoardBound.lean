import NR53.WideLabBoardCheckout

/-! Read the selected positions, then copy back the surviving rows at the current addresses. -/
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
open Branched.Rescan.Period.Hidden
variable {δ : ℝ} {X₁ : Type} [Fintype X₁] {τ₁ : Reprice.Task X₁ n}
  {W₀ : Fin n → Fin n → F} {M₁ : (Fin n → F) →ₗ[F] (Fin n → F)}
  {E₁ : (Fin n → F) ≃ₗ[F] (Fin n → F)} {board₀ : Flip.Board F}
variable {mask : Mem Bool} {x₁ : Desk F × Flip.Board F}
  {G₂ : Form F (Fin (span n) → F)} {σ' : Fin (span n) → Bool}
  {u₃ : Fin (span n)} {X₂ : List (Fin (span n))}
  {K₁ : Form F (Fin m → F)} {N η : ℕ} {n₀ r₂ η₀ N₀ : J → ℕ}
  {u₂ : J → Tables} {x₂ : J → Cabinet F} {b₂ : J → Flip.Board F}
  {d₂ : J → Desk F} {a₃ : Tables} {mask₂ : J → Mem Bool}

abbrev Settle (F : Type) := (Desk F × Flip.Board F) × Mem Bool

def billingOrder (x : Settle F) := request x.1.1 x.1.2 x.2

def lifted (x : Settle F) : LiftIn F := (x.1.1,Flip.run (billingOrder x))

def trimCost (x : LiftIn F) :=
  ((enumerate (currentColor x) (currentWidth x)).1:ℝ) * ((currentWidth x:ℝ)+1)

theorem paid_order (x : J → Settle F) (v : Budget T)
    (w : ∀ i, (span (x i).1.1.width:ℝ) ≤ T i) :
    Paid F x (fun i => billingOrder (x i)) T := by
  let a := Fixed.var (F:=F) (X:=Settle F)
  let y := Fixed.var (F:=F) (X:=Settle F × ℕ)
  let d := y.fst.fst.fst
  let i := y.snd
  have b := ((i.lt (Desk.fixed_width d)).both (fixed_visible (Desk.fixed_screen d) i)).both
    (y.fst.snd.get (d.fst.fst.fst.snd.snd.get i))
  have q := (b.either (Desk.fixed_reserved true d i)).either (Desk.fixed_reserved false d i)
  exact Paid.input.fst.snd.pair ((Desk.fixed_span a.fst.fst).payTab (.bit false) q x v w)

theorem paid_trimmed (x : J → LiftIn F) (v : Budget T)
    (w : ∀ i, (currentWidth (x i):ℝ) ≤ T i) (h : ∀ i, trimCost (x i) ≤ T i) :
    Paid F x (fun i => trimmed (x i)) T := by
  let a := Fixed.var (F:=F) (X:=LiftIn F)
  let y := Fixed.var (F:=F) (X:=LiftIn F × ℕ)
  let z := Fixed.var (F:=F) (X:=(LiftIn F × ℕ) × ℕ)
  let p := y.fst.fst.fst.fst.fst.snd.fst
  let q := z.fst.fst.fst.fst.fst.fst.snd.fst
  exact Circuit.paid_paint (c:=currentColor) (h:=currentCell) (w:=currentWidth)
    a.fst.fst.snd.snd.fst (y.fst.snd.snd.fst.get (p.get y.snd))
    (Flip.fixed_cell z.fst.fst.snd (q.get z.fst.snd) (q.get z.snd)) x v w h

structure PivotCosts (n η : ℕ) (x : Settle F) (δ : ℝ) : Prop where
  positive : 0 < η
  length : x.1.1.width = n
  width : (billingOrder x).1.1 = span n
  dim : Flip.height (Flip.build (billingOrder x)) ≤ (billingOrder x).1.1
  rank : Flip.height (Flip.build (billingOrder x)) ≤ 48*η^12
  paid : (currentWidth (lifted x):ℝ) ≤ headRate δ n η
  trim : trimCost (lifted x) ≤ headRate δ n η

/-! Bound the joint principal pivot by one rectangular product at full rank. -/
theorem paid_checkout (x : J → Settle F) (e : 0 < δ)
    (h : ∀ i, PivotCosts (n₀ i) (η₀ i) (x i) δ) :
    Paid F x (fun i => checkout (x i).1.1 (x i).1.2 (x i).2)
      (fun i => headRate δ (n₀ i) (η₀ i)) := by
  let Λ := fun i => headRate δ (n₀ i) (η₀ i)
  have p (i) : 0 < 64*η₀ i^12 := Nat.mul_pos (by decide) (pow_pos (h i).positive _)
  have v : Budget Λ := fun i => headCost_one e (p i)
  have w := paid_order x v (fun i => by rw [(h i).length];exact headCost_width e (p i))
  have m := Flip.uniform (fun i => billingOrder (x i)) (square_product F _ e)
    (by linarith : 2 < 9/4+δ) (fun i => 24*η₀ i^12) (fun i => (h i).dim)
    (fun i => by have z := (h i).rank;omega)
  have b : Paid F x (fun i => lifted (x i)) Λ := by
    refine Paid.input.fst.fst.pair (w.seq (m.mono ?_))
    intro i
    have a : 0 < η₀ i^12 := pow_pos (h i).positive _
    have d : 2*(24*η₀ i^12)+1 ≤ 64*η₀ i^12 := by omega
    have u : (billingOrder (x i)).1.1 + 1 ≤ span (n₀ i)+64*η₀ i^12 := by
      rw [(h i).width];omega
    exact (WideChoice.increase (by linarith : 2 ≤ 9/4+δ) d u).trans (WideChoice.use_plain ..)
  exact b.seq (paid_trimmed _ v (fun i => (h i).paid) (fun i => (h i).trim))

/-! Measured active rows in the joint principal pivot and projected submatrix. -/
theorem tally_map (s : Fin n → Bool) (f : Fin m ↪ Fin n) :
    tally (s ∘ f) ≤ tally s := by
  have g : (univ.filter (fun i => (s ∘ f) i)).image f ⊆ univ.filter (fun i => s i) := by
    intro i hi
    obtain ⟨j,d,rfl⟩ := mem_image.mp hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp d).2⟩
  unfold tally
  exact (card_image_of_injective _ f.injective).symm.le.trans (card_le_card g)

theorem Closing.visible_size (h₀ : Closing d e B D k σ H)
    (q : Flip.Encodes board (physical G₂) σ') :
    (enumerate (currentColor (d,board)) (currentWidth (d,board))).1 ≤ tally σ' := by
  refine le_trans (row_number (σ:=σ' ∘ e.trans (original n)) (c:=currentColor (d,board))
    h₀.board.size ?_).le (tally_map ..)
  intro i
  change board.2.1 (d.log.route.2.1 i.val) = _
  rw [h₀.stored.link.label]
  exact q.color (original n (e i))

theorem Closing.costs (h₀ : Closing d e B D k σ H) (t : CutList l₀)
    (q : Flip.Correct (request d board mask) (physical G₂) (inputColor d.screen B D)
      (wholeList e B l₀ Z₀)) (u : 0 < δ) (p : 0 < η)
    (rank : tally σ + 4*Fintype.card V + 1 ≤ 16*η^12) :
    PivotCosts n η ((d,board),mask) δ := by
  have g := (h₀.bounds t).2
  have v : 0 < η^12 := pow_pos p _
  have a := (Flip.planned q).sizes
  obtain ⟨J,_,_,j,_⟩ := Spin.root q.nodup q.legal
  have c := Flip.correct q j (J.table_alt _)
  have l := h₀.visible_size c
  have w := switched_size q.src.graded q.src.alt q.legal
  rw [Fintype.card_subtype,Fintype.card_subtype] at w
  change tally (switched (inputColor d.screen B D) (wholeList e B l₀ Z₀)) ≤
    3*tally (inputColor d.screen B D) at w
  have r := a.2
  rw [Fintype.card_subtype] at r
  have z : 3*tally (inputColor d.screen B D) ≤ 48*η^12 := by omega
  have y : currentWidth (lifted ((d,board),mask)) = m := h₀.board.size
  have m' : m ≤ span n := by
    have d₀ : m ≤ n := by simpa using Fintype.card_le_of_injective e e.injective
    unfold span;omega
  refine ⟨p,h₀.width,q.src.size,a.1.trans_eq q.src.size.symm,r.trans z,?_,?_⟩
  · rw [y]
    exact (Nat.cast_le.mpr m').trans (headCost_width u (by omega))
  have j₀ : (enumerate (currentColor (lifted ((d,board),mask)))
      (currentWidth (lifted ((d,board),mask)))).1 ≤ 48*η^12 := l.trans (w.trans z)
  have b : (48*η^12)+1 ≤ 64*η^12 := by omega
  unfold trimCost
  exact (mul_le_mul_of_nonneg_left (add_le_add
    (show (currentWidth (lifted ((d,board),mask)):ℝ) ≤ span n by rw [y]; exact_mod_cast m') (le_refl (1:ℝ)))
    (by positivity)).trans ((stageBudget.rows j₀ n).trans (stage_le u b))

/-! Return the auxiliary board and its actual pivot mask together with the compressed answer. -/
def rescued (n r : ℕ) (x : Cabinet F) (a : Tables)
    (b : Flip.Board F) (d : Desk F) (mask : Mem Bool) :=
  let g := released n r x a b d
  (g,withdrawn d mask,checkout d g mask)

structure Permit (n r η N : ℕ) (x : Cabinet F) (a : Tables) (b : Flip.Board F)
    (d : Desk F) (mask : Mem Bool) (δ : ℝ) : Prop where
  charges : Invoice n r η N x a b d δ
  final : PivotCosts n η ((d,released n r x a b d),mask) δ

theorem paid_rescued (e : 0 < δ) (t : δ ≤ 1/2)
    (q : ∀ i, Permit (n₀ i) (r₂ i) (η₀ i) (N₀ i) (x₂ i) (u₂ i)
      (b₂ i) (d₂ i) (mask₂ i) δ) :
    Paid F (fun i => (((Uncut.thin (x₂ i),u₂ i,b₂ i),d₂ i),mask₂ i))
      (fun i => rescued (n₀ i) (r₂ i) (x₂ i) (u₂ i) (b₂ i) (d₂ i) (mask₂ i))
      (fun i => entryFee δ (η₀ i) (N₀ i) 15) := by
  let x := fun i => (((Uncut.thin (x₂ i),u₂ i,b₂ i),d₂ i),mask₂ i)
  let y := fun i => ((d₂ i,released (n₀ i) (r₂ i) (x₂ i) (u₂ i) (b₂ i) (d₂ i)),mask₂ i)
  let U := fun i => headRate δ (n₀ i) (η₀ i)
  let Λ := fun i => entryFee δ (η₀ i) (N₀ i) 15
  have p : Budget U := fun i => (q i).charges.front.one
  have v : ∀ i, U i ≤ (10000000:ℕ)*Λ i := by
    intro i
    rw [Nat.cast_ofNat]
    exact bound_head e t (q i).charges.ticket
  let a := Paid.input (F:=F) (a:=x) (T:=Λ)
  have m := a.fst.seq (paid_released e t (fun i => (q i).charges))
  have c : Paid F x y Λ := (a.fst.snd.pair m).pair a.snd
  have w := paid_order y p (fun i => by
    rw [(q i).final.length]
    exact headCost_width e (Nat.mul_pos (by decide) (pow_pos (q i).final.positive _)))
  exact m.pair ((c.seq (w.grow 10000000 v)).snd.pair
    (c.seq ((paid_checkout y e (fun i => (q i).final)).grow 10000000 v)))

end Ledger

end NR53.Wedge.Spin.Deferred
