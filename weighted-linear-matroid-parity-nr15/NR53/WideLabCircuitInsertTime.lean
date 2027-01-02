import NR53.WideLabCircuitLanes

/-! Extend the visible matrix by deleted coordinates and by empty mandatory positions, retaining the exact number of real rows. -/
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

section

namespace Window
variable (x : Window F)

def visibleSide (i : ℕ) := decide (i < x.1.1) && x.lit i
def rowEntry (i j : ℕ) := if j < x.1.1 then x.atCell i j else 0
def outBoard : Flip.Board F :=
  Circuit.paint (fun t : Window F => span t.1.1) visibleSide rowEntry x

end Window

def covering (x : Window F) (n : ℕ) (i : Fin (span n)) := x.visibleSide i.val

theorem original_at (i : Fin (span n)) :
    i ∈ Set.range (original n) ↔ i.val < n := by
  constructor
  · rintro ⟨i,rfl⟩
    exact i.isLt
  exact fun a => ⟨⟨_,a⟩,rfl⟩

namespace Visible
variable (h₀ : Visible x₀ e σ H)
include h₀

theorem lit_original (i : Fin n) : covering x₀ n (original n i) = x₀.lit i.val := by
  change (decide (i.val < x₀.1.1) && x₀.lit i.val) = _
  simp [h₀.carries.size,i.isLt]

theorem lit_external {i : Fin (span n)} (u : i ∉ Set.range (original n)) :
    covering x₀ n i = false := by
  simp [covering,Window.visibleSide,h₀.carries.size,(original_at _).not.mp u]

theorem cover_height : tally (covering x₀ n) = tally σ := by
  let f := e.trans (original n)
  have v : univ.filter (fun i => covering x₀ n i) =
      (univ.filter (fun i => σ i)).image f := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro h
      have r : i ∈ Set.range (original n) := by
        by_contra b;rw [h₀.lit_external b] at h;contradiction
      obtain ⟨i,rfl⟩ := r
      rw [h₀.lit_original] at h
      obtain ⟨j,rfl⟩ := h₀.surviving ((h₀.flags_at i).trans h)
      exact ⟨j,(h₀.lit_at j).symm.trans h,rfl⟩
    rintro ⟨i,h,rfl⟩
    exact (h₀.lit_original (e i)).trans ((h₀.lit_at i).trans h)
  rw [tally,v,card_image_of_injective _ f.injective]
  rfl

end Visible

end

/-! The visible contact extended by zeros is computed without visiting a deleted row. -/
theorem pad_grade {r : Fin m ↪ Fin n}
    {u : Fin n → Bool} (q : ∀ i, u (r i) = σ i)
    (g : Graded (physical H) σ Bool.not) :
    Graded (physical (Pad r H)) u Bool.not := by
  intro i j h
  change H.val (Crop.take F r (axis F i)) (Crop.take F r (axis F j)) ≠ 0 at h
  by_cases a : i ∈ Set.range r
  case neg => exact (h (by rw [take_out a,map_zero,LinearMap.zero_apply])).elim
  by_cases b : j ∈ Set.range r
  case neg => exact (h (by rw [take_out b,map_zero])).elim
  obtain ⟨i,rfl⟩ := a
  obtain ⟨j,rfl⟩ := b
  rw [take_axis,take_axis] at h
  rw [q,q]
  exact g i j h

def initial (e : Fin m ↪ Fin n) (H : Form F (Fin m → F)) := Pad (original n) (Pad e H)

theorem Visible.initial (h : Visible x₀ e σ H) :
    Flip.Encodes x₀.outBoard (physical (Ledger.initial e H)) (covering x₀ n) := by
  refine Circuit.colored (x:=x₀) (w:=fun x => span x.1.1)
    (c:=Window.visibleSide) (h:=Window.rowEntry) (congrArg span h.carries.size)
    (fun i => rfl) ?_ (pad_grade h.lit_original (pad_grade h.lit_at h.board.graded))
  intro i j f
  change covering x₀ n i = true at f
  have a : i ∈ Set.range (original n) := by
    by_contra d;rw [h.lit_external d] at f;contradiction
  obtain ⟨i,rfl⟩ := a
  rw [h.lit_original] at f
  change x₀.rowEntry i.val j.val =
      (Pad e H).val (Crop.take F (original n) (axis F (original n i)))
        (Crop.take F (original n) (axis F j))
  rw [Window.rowEntry,h.carries.size,take_axis]
  by_cases v : j ∈ Set.range (original n)
  · obtain ⟨j,rfl⟩ := v
    rw [ite_eq_left ((original_at _).mp ⟨j,rfl⟩),take_axis]
    have c := (h.flags_at i).trans f
    exact (h.read c j).symm.trans (h.read_entry c j)
  rw [ite_eq_right ((original_at _).not.mp v),take_out v,map_zero]

/-! On an old cell, the intermediate and final real colors coincide with its two stored side assignments. -/
section

def stageColor (x : Window F) (B : Base V n) (D : V → Act F n) :=
  adjusted B D true (covering x n)

def inputColor (x : Window F) (B : Base V n) (D : V → Act F n) :=
  adjusted B D false (stageColor x B D)

namespace Closing
variable (h₀ : Closing d e B D k σ H)
include h₀

theorem bit_change (o : Bool) (i : Fin n) (g : V) (b : i ∈ B.area g)
    (side : Fin (span n) → Bool) :
    adjusted B D o side (original n i) =
      if i = seat B D o g then !(side (original n i)) else side (original n i) := by
  have a : retire B D o (original n i) = true ↔ i = seat B D o g := by
    rw [(placed B D o).remove]
    constructor
    · rintro ⟨j,t⟩
      have v : seat B D o j = i := (original n).injective t
      have p := B.eq (h₀.seat_mem o j) (v.symm ▸ b)
      rw [← p,v]
    rintro rfl;exact ⟨g,rfl⟩
  have z : original n i ∉ Set.range (B.fresh o) := by
    rintro ⟨j,c⟩
    exact disjoint_slots o (B.axis j) ⟨i,c.symm⟩
  simp only [adjusted,stepColor,a,(placed B D o).unmarked _ z]

theorem middle_color (g : V) (i : Fin n) (v : i ∈ B.area g) :
    hues B g i = signs (stageColor d.screen B D) (original n i) := by
  have f := h₀.shade v
  change switch (pins D g) (hues B g) i = if d.screen.flags i.val then 1 else -1 at f
  rw [h₀.table.flags_at,switch] at f
  unfold Branched.signs
  rw [stageColor,h₀.bit_change true i g v,h₀.table.lit_original]
  change hues B g i = if (if i = pins D g then !d.screen.lit i.val else d.screen.lit i.val)
    then 1 else -1
  by_cases u : i = pins D g
  · subst i
    cases k : d.screen.lit (pins D g).val <;> simp [k] at f ⊢ <;> omega
  simp only [ite_eq_right u] at f ⊢
  exact f

theorem input_color (g : V) (i : Fin n) (v : i ∈ B.area g) :
    B.side i = signs (inputColor d.screen B D) (original n i) := by
  have f := h₀.middle_color g i v
  unfold Branched.signs at f ⊢
  rw [hues,switch] at f
  rw [inputColor,h₀.bit_change false i g v]
  simp only [seat,Bool.false_eq_true,ite_false]
  by_cases u : i = B.axis g
  · subst i
    cases k : stageColor d.screen B D (original n (B.axis g)) <;> simp [k] at f ⊢ <;> omega
  simp only [ite_eq_right u] at f ⊢
  exact f

end Closing

end

/-! Charge only the listed rows of the visible initial table. -/
section

namespace Window

def charge (x : Window F) :=
  ((span x.1.1:ℝ)+1) * (((enumerate x.visibleSide (span x.1.1)).1:ℝ)+1)

theorem paid_board (a : J → Window F) :
    Paid F a (fun i => (a i).outBoard) (fun i => (a i).charge) := by
  let t := Fixed.var (F:=F) (X:=Window F)
  let y := Fixed.var (F:=F) (X:=Window F × ℕ)
  let z := Fixed.var (F:=F) (X:=(Window F × ℕ) × ℕ)
  let g := t.fst.fst
  let c := (y.snd.lt y.fst.fst.fst).both (fixed_lit y.fst y.snd)
  let r := Fixed.by_test (z.snd.lt z.fst.fst.fst.fst)
    (fixed_out z.fst.fst z.fst.snd z.snd) (.lit 0)
  refine Circuit.paid_paint (c:=visibleSide) (h:=rowEntry) (w:=fun x : Window F => span x.1.1)
    ((g.inc g).inc g) c r a ?_ ?_ ?_
  · intro i
    exact one_le_mul_of_one_le_of_one_le (by simp) (by simp)
  · intro i
    exact (le_add_of_nonneg_right zero_le_one).trans
      (le_mul_of_one_le_right (by positivity) (by simp))
  intro i
  rw [charge,mul_comm]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)

end Window

theorem Visible.charge_eq (h : Visible x₀ e σ H) :
    x₀.charge = ((span n:ℝ)+1) * ((tally σ:ℝ)+1) := by
  rw [Window.charge,h.carries.size]
  rw [row_number (σ:=covering x₀ n) rfl (fun _ => rfl),h.cover_height]

end

/-! The scans and reflections for adding a mandatory layer use at most a linear factor per old coordinate and row. -/
def stageBudget (n r : ℕ) := ((span n:ℝ)+1) * ((r:ℝ)+1)

theorem stageBudget.one (n r : ℕ) : 1 ≤ stageBudget n r :=
  one_le_mul_of_one_le_of_one_le (by simp) (by simp)

theorem stageBudget.lower (n r : ℕ) : (span n:ℝ) ≤ stageBudget n r :=
  (le_add_of_nonneg_right zero_le_one).trans (le_mul_of_one_le_right (by positivity) (by simp))

theorem stageBudget.rows {s : ℕ} (u : s ≤ r) (n : ℕ) :
    (s:ℝ)*((span n:ℝ)+1) ≤ stageBudget n r := by
  rw [stageBudget,mul_comm]
  exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr u).trans
    (le_add_of_nonneg_right zero_le_one)) (by positivity)

def Desk.bill (d : Desk F) (o : Bool) (b : Flip.Board F) :=
  let v := d.shift o b
  (span d.width:ℝ) + ((b.1:ℝ)+1) * ((enumerate v.next b.1).1+1:ℝ)

theorem pay_insertion (o : Bool) (a : J → Desk F × Flip.Board F) :
    Paid F a (fun i => ((a i).1.shift o (a i).2).result)
      (fun i => (a i).1.bill o (a i).2) := by
  let B := fun i => (a i).1.bill o (a i).2
  have q : Budget B := by
    intro i
    exact (one_le_mul_of_one_le_of_one_le (by simp) (by simp)).trans
      (le_add_of_nonneg_left (by positivity))
  refine (Desk.pay_shift o a q (fun _ => le_add_of_nonneg_right (by positivity))).seq
    (Shift.paid _ q ?_ ?_)
  · intro i
    exact ((le_add_of_nonneg_right zero_le_one).trans
      (le_mul_of_one_le_right (by positivity) (by simp))).trans
        (le_add_of_nonneg_left (by positivity))
  intro i
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (by positivity)).trans (le_add_of_nonneg_left (by positivity))

end Ledger

end NR53.Wedge.Spin.Deferred
