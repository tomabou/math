import NR15.Root.MdCycleBook
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Cycle
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger Crop
open scoped symmDiff Classical
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B B' : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {l : ℤ} {i j a₀ b₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ Γ' : V → Upper (Fin n)} {U U' : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β β' : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F
local notation "Iso" => (Fin n → F) ≃ₗ[F] (Fin n → F)

variable {O O' : V → FamilyOut F (Fin n)} {k : ℕ} {δ : ℤ} {η : Fin n → ℤ}
  {f : Fin n → Fin n → Prop} {E E' : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r p h : ℕ} {J V₀ : Selection p} {S S' : Selection r} {a : Layout p S n} 
  {A : Mat F r p} {w₀ : Fin p → ℤ} {L : Prices r h}
  {e e' : Fin n ≃ Fin n} {v w : Act F n} {X₀ : Set (Fin n)}
local notation "emb" => (Function.Embedding.refl (Fin n))
local notation "incl₀" => (incl F e.toEmbedding)

open NR53.Branched.Rescan.Period
variable {z₁ w₁ : Mem ℕ} {u : Ids} {p₀ : Mem ℤ}
    {v₀ : Leaf F} {r₁ : Ledger.Palette} {d₁ : Binder F}
    {ι : Type*} {Λ : ι → ℝ}


section
variable {Z : Type} {s : Z → Mem ℕ} {a b : Z → Ids} {x : Z → Grid F}

theorem pay_image (u : Fixed F s) (v : Fixed F a)
    (d : ι → Z) (h : Budget Λ) (t : ∀ i, ((a (d i)).1:ℝ) ≤ Λ i) :
    Paid F d (fun i => image (s (d i)) (a (d i))) Λ := by
  let y := Fixed.var (F:=F) (X:=Z × ℕ)
  exact (v.fst.paid d h).pair (v.fst.payTab (.num 0)
    ((y.fst.seq u).get ((y.fst.seq v).snd.get y.snd)) _ h t)

theorem pay_grid (u : Fixed F s) (v : Fixed F a) (w : Fixed F b) (M : Fixed F x)
    (d : ι → Z) (h : Budget Λ)
    (t : ∀ i, ((a (d i)).1:ℝ)*((b (d i)).1+1) ≤ Λ i) :
    Paid F d (fun i => remapGrid (s (d i)) (a (d i)) (b (d i)) (x (d i))) Λ := by
  let y := Fixed.var (F:=F) (X:=Z × ℕ)
  let z := Fixed.var (F:=F) (X:=(Z × ℕ) × ℕ)
  let T := fun i => ((b (d i)).1:ℝ)+1
  refine pay_uniform (v:=fun y i => Ledger.index (b y) (0:F)
    (fun j => x y (s y i) (s y j))) h v (Fixed.lit 0).empty
      (show Budget T from fun _ => by simp [T]) t ?_
  let l := z.fst.fst.seq u
  exact pay_index (y.fst.seq w) (.lit 0)
    (((z.fst.fst.seq M).get (l.get z.fst.snd)).get (l.get z.snd)) _
    (fun _ => by simp [T]) (fun _ => le_add_of_nonneg_right zero_le_one)
end

abbrev LeafWire (F : Type) := Mem ℕ × Mem ℕ × Ids × Leaf F

def bill (r : Ids) (y : Leaf F) : ℝ :=
  ((y.1.1.group.1:ℝ)+1)*((y.1.1.keys.1:ℝ)+r.1+1)

theorem bill_one (r : Ids) (y : Leaf F) : 1 ≤ bill r y :=
  one_le_mul_of_one_le_of_one_le (by simp) (le_add_of_nonneg_left (by positivity))

set_option maxHeartbeats 1000000 in
theorem pay_leaf (d : ι → LeafWire F) :
    Paid F d (fun i => leaf (d i).1 (d i).2.1 (d i).2.2.1 (d i).2.2.2)
    (fun i => bill (d i).2.2.1 (d i).2.2.2) := by
  let T := fun i => bill (d i).2.2.1 (d i).2.2.2
  have h : Budget T := fun _ => bill_one _ _
  have group (i) : ((d i).2.2.2.1.1.group.1:ℝ) ≤ T i := by
    unfold T bill
    exact (le_add_of_nonneg_right zero_le_one).trans
      (le_mul_of_one_le_right (by positivity) (by simp; positivity))
  have key (i) : ((d i).2.2.2.1.1.keys.1:ℝ) ≤ T i := by
    unfold T bill
    exact ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right zero_le_one)).trans
      (le_mul_of_one_le_left (by positivity) (by simp))
  let t := Fixed.var (F:=F) (X:=LeafWire F)
  let f := t.snd.snd.snd.fst.fst
  have g := pay_image t.snd.fst f.fst.fst d h group
  have k := pay_image t.snd.fst f.snd.fst d h key
  let l := Fixed.var (F:=F) (X:=LeafWire F × Ids × Ids)
  let a := Fixed.var (F:=F) (X:=(LeafWire F × Ids × Ids) × ℕ)
  let args := fun i => (d i,image (d i).2.1 (d i).2.2.2.1.1.group,
      image (d i).2.1 (d i).2.2.2.1.1.keys)
  have data : Paid F d args T := Paid.input.pair (g.pair k)
  let y := a.fst.fst.snd.snd.snd.fst
  have p := pay_index l.snd.fst (.int 0)
    (y.fst.fst.snd.get (a.fst.fst.fst.get a.snd)) args h group
  have q := pay_index l.snd.snd (.bit false)
    (y.snd.get (a.fst.fst.fst.get a.snd)) args h key
  have G := pay_grid l.fst.fst l.snd.snd l.snd.fst
    l.fst.snd.snd.snd.fst.fst.snd.snd args h (by
      intro i
      change ((d i).2.2.2.1.1.keys.1:ℝ)*((d i).2.2.2.1.1.group.1+1) ≤ _
      unfold T bill
      rw [mul_comm];gcongr;linarith)
  have H := pay_grid l.fst.fst l.fst.snd.snd.fst l.snd.fst
    l.fst.snd.snd.snd.snd args h (by
      intro i
      change ((d i).2.2.1.1:ℝ)*((d i).2.2.2.1.1.group.1+1) ≤ _
      unfold T bill
      rw [mul_comm];gcongr;linarith)
  exact (((g.pair (data.seq p)).pair (k.pair (data.seq G))).pair (data.seq q)).pair (data.seq H)
end NR53.Wedge.Spin.Deferred.Nested.Cycle
