import NR15.Root.MdExtraction
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Slice
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u v r z x y : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}
local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ
variable {χ : Fin n → Bool} {pick : ℕ → Prop} {L : Layers}
local notation "fin" => Runs.tip D
local notation "src" => block L
local notation "lo₀" => start L
local notation "hi₀" => stop L

local notation "φ" => compact n κ L p₀
local notation "Λ" => orderTag n (compact n κ L p₀)
local notation "place" => Old.area n (compact n κ L p₀)
local notation "ax" => Old.pin n (compact n κ L p₀)
local notation "u₁" => Old.delta n κ
local notation "u₂" => Old.delta n (compact n κ L p₀)
local notation "slot" => lengthAt (orderTag n (compact n κ L p₀))
local notation "begin₀" => beginAt (orderTag n (compact n κ L p₀))


local notation "loc" => address n L p₀

variable {p : Fin n}

open NR53.Nested
variable {b₀ : Mem Bool} {R : Grid F}

/-- Unpack the result on the black rows, using one chain index per row. -/
abbrev Fetch (F : Type) := Sight F × Replace.Packet F

def getRow (x : Fetch F) (i : ℕ) :=
  let p := path x.2 i
  tab 0 x.1.1.1 fun j => excerpt x.1 (locate x.2 p j) i j

def getTable (x : Fetch F) (a : Compact.Directory) :=
  let y := tab (fun _ => (0:F)) (Compact.count a) fun k => getRow x (Compact.row a k)
  tab (fun _ => (0:F)) x.1.1.1 fun i => y (Compact.whereIs a i)

def lookup (n : ℕ) (κ : Replace.Packet F) (p₀ : Mem ℕ) (L : Layers)
    (b : Mem Bool) (R : Grid F) :=
  getTable (capture n κ p₀ L b R,compact n κ L p₀) (Compact.build b n)

omit [NeZero n] in
theorem lookup_eq (v : b₀ i.val = true) (j : Fin n) :
    lookup n κ p₀ L b₀ R i.val j.val = extract n κ p₀ L b₀ R i.val j.val := by
  obtain ⟨y,z⟩ := (Compact.built b₀ n).right _ i.isLt v
  let x : Fetch F := (capture n κ p₀ L b₀ R,compact n κ L p₀)
  change (tab (fun _ => 0) n (fun i => tab (fun _ => 0) (Compact.count (Compact.build b₀ n))
      (fun k => getRow x (Compact.row (Compact.build b₀ n) k))
      (Compact.whereIs (Compact.build b₀ n) i)) i.val) j.val = _
  rw [tab_in _ _ i.isLt,tab_in _ _ y,z,getRow]
  rw [tab_in _ _ (show j.val < x.1.1.1 from j.isLt)]
  rfl

abbrev Check (F : Type) := ((Fetch F × ℕ) × Ids) × ℕ

theorem pay_cell (a : ι → Check F) (v : Budget S)
    (r : ∀ i, (logFactor (a i).1.2.1:ℝ) ≤ S i) :
    Paid F a (fun i => excerpt (a i).1.1.1.1
      (locate (a i).1.1.1.2 (a i).1.2 (a i).2) (a i).1.1.2 (a i).2) S := by
  let h := fun (x : Check F) k => places x.1.1.1.2 (x.1.2.2 k) x.2
  have b := Front.Archive.pay_cut (F:=F) (m:=fun x : Check F => x.1.2.1)
    (p:=h) a (by circuit) (by unfold h; circuit)
  have g : Fixed F (fun x : Check F × ℕ => excerpt x.1.1.1.1.1
      (if x.2 < x.1.1.2.1 then x.1.1.2.2 x.2 else x.1.1.1.1.2.1)
      x.1.1.1.2 x.1.2) := by circuit
  exact (Paid.input.pair (b.mono r)).thenFixed g v

def rate (N : ℕ) : ℝ := base N * logFactor N

theorem line_one (N : ℕ) : 1 ≤ rate N :=
  one_le_mul_of_one_le_of_one_le (one_base _) (Nat.one_le_cast.mpr (logFactor_pos _))

theorem paid_row (a : ι → Fetch F × ℕ) (d : ι → ℕ)
    (u : ∀ i, (a i).1.1.1.1 ≤ d i) (h : ∀ i, (a i).1.2.1 ≤ d i) :
    Paid F a (fun i => getRow (a i).1 (a i).2) (fun i => rate (d i)) := by
  let T := fun i => rate (d i)
  let C := fun i => ((logFactor (d i)):ℝ)
  let D := fun i => (a i).1.1.1.1
  have s : Budget C := fun _ => Nat.one_le_cast.mpr (logFactor_pos _)
  have v : Budget T := fun _ => line_one _
  have w (i) : (a i).1.2.1 ≤ d i := h i
  have b : Fixed F (fun x : (Fetch F × ℕ) × ℕ => places x.1.1.2 x.2 x.1.2) := by circuit
  have q := Fixed.left.snd.fst.enumerate b a v (fun i => (base_nat (w i)).trans
    (le_mul_of_one_le_right (zero_le_one.trans (one_base _)) (s i)))
  have z : Fixed F (fun _ : (Fetch F × ℕ) × Ids => (0:F)) := by circuit
  let B := fun i => (a i,path (a i).1.2 (a i).2)
  refine (Paid.input.pair q).seq (Paid.tabulate (a:=B) (n:=D) v s 1 ?_
    Paid.input.fst.fst.fst.fst.fst (z.paid _ v) (pay_cell _ (s.pull (fun i : Tick D => i.1)) ?_))
  · intro i
    rw [Nat.cast_one,one_mul]
    exact mul_le_mul_of_nonneg_right (base_nat (u i)) (Nat.cast_nonneg _)
  intro i
  exact Nat.cast_le.mpr (logFactor_mono ((Compact.built _ _).bound.trans (w i.1)))

theorem paid_table (a : ι → Fetch F × Compact.Directory) (d : ι → ℕ)
    (u : ∀ i, (a i).1.1.1.1 ≤ d i) (h : ∀ i, (a i).1.2.1 ≤ d i) (v : Budget S)
    (x : ∀ i, ((a i).1.1.1.1:ℝ) ≤ S i)
    (y : ∀ i, (Compact.count (a i).2:ℝ) * rate (d i) ≤ S i) :
    Paid F a (fun i => getTable (a i).1 (a i).2) S := by
  let D := fun i => Compact.count (a i).2
  let r := fun i => rate (d i)
  let A := Fetch F × Compact.Directory
  have t : Budget r := fun _ => line_one _
  have w : Fixed F (fun _ : A => (fun _ : ℕ => (0:F))) := by circuit
  have z : Fixed F (fun x : A × ℕ => (x.1.1,Compact.row x.1.2 x.2)) := by circuit
  have b := z.paid (fun i : Tick D => (a i.1,i.2.val)) (t.pull (fun i => i.1))
  have p := Paid.tabulate (f:= fun i k => getRow (a i).1 (Compact.row (a i).2 k)) (n:=D) v t 1 (by simpa [D,r] using y) Paid.input.snd.fst.fst.fst
    (w.paid a v) (b.seq (paid_row (fun i : Tick D => ((a i.1).1,Compact.row (a i.1).2 i.2.val)) (fun i => d i.1) (fun i => u i.1) (fun i => h i.1)))
  have g : Fixed F (fun x : ((A × Grid F) × ℕ) =>
    x.1.2 (Compact.whereIs x.1.1.2 x.2)) := by circuit
  exact (Paid.input.pair p).seq
    (Fixed.left.fst.fst.fst.fst.payTab (Fixed.left.seq w) g _ v x)

end NR15.Root.Slice
