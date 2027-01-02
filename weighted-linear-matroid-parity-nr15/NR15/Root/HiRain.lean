import NR15.Root.HiReceipt

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Logbook
open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar
variable {F : Type} [Field F] [DecidableEq F] {n k l a b t s : ℕ}
  {i j : Fin n} {f g : Replace.Packet F}
  {p q : Pile F} {x y : Cabinet F}
local notation "P" => Old.area n f

open NR53.Phys.Bands
local notation "U" => Prod.fst f

open NR15.Ridge
local notation "Q" => Old.area n g
local notation "V" => Prod.fst g
variable {r d : ℕ}


open NR53.Wedge NR53.Skew NR53.Wedge.Spin NR53.Phys.Reader NR53.Phys.Reader.Collect
variable [NeZero n] {I : Set ℕ} {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
local notation "H" => Old.pin n f
local notation "D" => Old.delta n f
local notation "A" => Old.advance n f

variable {b₀ : F} {h : Proper n f}

variable {u : Mem ℕ} {p₀ : ℕ → ℕ} {y₀ : Replace.Packet F}

variable {h₀ : ℕ} {f' g' : Replace.Packet F} {z : Mem ℕ}
open Matrix NR53.Skew.Hubs
variable {C : Matrix (Fin n) (Fin n) F} {W : Grid F}

def Shows (h : ℕ) (C : Matrix (Fin n) (Fin n) F) (W : Grid F) :=
  ∀ i j : Fin n, i.val < h → W (i.val+1) (j.val+1) = C i j

def four (W : Grid F) (v : Coefs F) (i j : ℕ) : F :=
  let a := v (i-1)
  let b := v (j-1)
  W i j + b.2 * W i (b.1+1) + a.2 * (W (a.1+1) j + b.2 * W (a.1+1) (b.1+1))

def paint (n h : ℕ) (W : Grid F) (v : Coefs F) :=
  rectangle (h+1) (n+1) (four W v)

theorem four_eq (C : Matrix (Fin n) (Fin n) F) (i j s t : Fin n) (a b : F) :
    (axis F i + a • axis F s) ⬝ᵥ C *ᵥ (axis F j + b • axis F t) =
      C i j + b * C i t + a * (C s j + b * C s t) := by
  rw [add_dotProduct,smul_dotProduct,axis_dot,axis_dot]
  change C i ⬝ᵥ _ + a * (C s ⬝ᵥ _) = _
  simp [dotProduct_add,dotProduct_smul]

theorem painted {a : Coefs F} (v : Represents h₀ M a) (e : Shows h₀ C W) :
    Shows h₀ (Uncut.change C M) (paint n h₀ W a) := by
  intro i j hi
  obtain ⟨s,p,r,l⟩ := v i
  obtain ⟨t,q,_,u⟩ := v j
  rw [paint,rectangle_in _ (Nat.succ_lt_succ hi) (Nat.succ_lt_succ j.isLt)]
  simp only [four,Nat.succ_sub_one,p,q,Uncut.change,Matrix.of_apply,l,u]
  rw [four_eq,e i j hi,e i t hi,e s j (r.mp hi),e s t (r.mp hi)]

def stripe (W : Grid F) (c : Mem F) (i j : ℕ) : F :=
  if i = 0 then c (j-1)
  else if c (i-1) = 0 ∧ c (j-1) = 0 then W i j else 0

def finalTable (n h : ℕ) (W : Grid F) (c : Mem F) :=
  rectangle (h+1) (n+1) (stripe W c)

theorem close_table (c : Mem F) (e : Shows h₀ C W) :
    Uncut.Depicts h₀ (cut c C) (fun i => c i.val) (finalTable n h₀ W c) := by
  constructor
  · intro i
    rw [finalTable,rectangle_in _ (Nat.succ_pos _) (Nat.succ_lt_succ i.isLt)]
    simp [stripe]
  intro i j hi
  rw [finalTable,rectangle_in _ (Nat.succ_lt_succ hi) (Nat.succ_lt_succ j.isLt)]
  simp [stripe,cut,e i j hi]

def column (n : ℕ) (x : Cabinet F) (f t : Replace.Packet F) (d : ℕ) (b : F) :=
  slice n x f (pointer n x t d) d b

def upward (n h : ℕ) (x : Cabinet F) (f t : Replace.Packet F) (W : Grid F) :=
  scan W (fun d Z => paint n h Z (column n x f t d 1))

def downward (n h : ℕ) (x : Cabinet F) (t : Replace.Packet F) : ℕ → Grid F → Grid F
  | 0,W => W
  | d+1,W => downward n h x t d (paint n h W (column n x t t d (-1)))

def shade (n h : ℕ) (x : Cabinet F) (f t : Replace.Packet F) (W : Grid F) (c : Mem F) :=
  finalTable n h (downward n h x t 6 (upward n h x f t W 6)) c

namespace Panorama
variable {t₀ : Replace.Packet F}
variable (pa : Panorama n h₀ x f g t₀)
include pa

theorem climb (e : Shows h₀ C W) (d : ℕ) :
    Shows h₀ (outbound n f C d) (upward n h₀ x f t₀ W d) := by
  induction d with
  | zero => exact e
  | succ d ih =>
    exact painted (shown pa.left (same ..) pa.dup pa.book pa.pass d 1) ih

theorem descend (e : Shows h₀ C W) (d : ℕ) :
    Shows h₀ (inbound n g d C) (downward n h₀ x t₀ d W) := by
  induction d generalizing C W with
  | zero => exact e
  | succ d ih =>
    rw [inbound,downward]
    have w : Passage n g g Set.univ := ⟨rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩
    exact ih (painted (shown pa.right pa.dup pa.dup pa.book w d (-1)) e)

theorem surface (e : Shows h₀ C W) (c : Mem F) :
    Uncut.Depicts h₀ (cut c (transfer n f g 6 C)) (fun i => c i.val)
      (shade n h₀ x f t₀ W c) :=
  close_table c (pa.descend (pa.climb e 6) 6)

end Panorama
end Logbook
end NR15.Root.High
