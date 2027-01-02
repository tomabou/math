import NR15.Root.MdFetch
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

open NR15.Flag
abbrev Step (F : Type) := (ℕ × Replace.Packet F × Mem Bool × Grid F)

def pack (x : Step F) := work x.1 x.2.1 x.2.2.1 x.2.2.2

theorem paid_cell_set (a : ι → ℕ × Match.Index) (v : Budget S) (t : ∀ i, ((a i).1:ℝ) ≤ S i) :
    Paid F a (fun i => cellSet (a i).1 (a i).2) S := by
  have z : Fixed F (fun _ : ℕ × Match.Index => (0:ℕ)) := by circuit
  have f : Fixed F (fun x : (ℕ × Match.Index) × ℕ => Match.back x.1.2 x.2) := by circuit
  have g : Fixed F (fun x : (ℕ × Match.Index) × ℕ => Match.entry x.1.2 x.2) := by circuit
  exact Paid.input.snd.fst.fst.fst.fst.pair
    ((Fixed.left.payTab z f a v t).pair (Fixed.left.payTab z g a v t))

theorem paid_pack (a : ι → Step F) (v : Budget S) (t : ∀ i, ((a i).1:ℝ) ≤ S i) :
    Paid F a (fun i => pack (a i)) S := by
  have y := Paid.input (F:=F) (a:=a) (T:=S)
  have b := (y.fst.pair y.snd.snd.fst).seq (Match.pay_index _ v t)
  have g : Fixed F (fun x : Step F => ((boundPacket x.1 x.2.1,(fun _ : ℕ => (0:ℤ)),x.2.2))) := by circuit
  exact (g.paid a v).pair ((y.fst.pair b).seq (paid_cell_set _ v t))

def cost (δ : ℝ) (x : Step F) (H s : ℕ) := Readout.bill δ (pack x) H s

def Picture (x : Step F) (H s : ℕ) := Readout.Room (pack x) H s

theorem pictured (u : Match.Straight n χ κ) (c : ∀ i, b₀ i.val = χ i)
    (a : Panel.Limits H κ.1 s) (b : Compact.count (Compact.build b₀ n)+κ.1+1 ≤ H*H) :
    Picture (n,κ,b₀,R) H s := by
  have y := route (R:=R) u c
  refine ⟨a,b,?_⟩
  intro o d
  obtain ⟨i,h,q,_⟩ := y.active _ d
  change (work n κ b₀ R).pos ((work n κ b₀ R).pin o) < (work n κ b₀ R).span
  rw [q]
  exact y.toPlaced.small h

theorem paid_shots (a : ι → Step F × ℕ) (s : ι → ℕ) (v : Budget S)
    (t : ∀ i, ((a i).1.1:ℝ) ≤ S i) (d : 0 < δ)
    (h : ∀ i, Picture (a i).1 (a i).2 (s i))
    (r : ∀ i, cost δ (a i).1 (a i).2 (s i) ≤ S i) :
    Paid F a (fun i => shots (pack (a i).1)) S := by
  have y := Paid.input (F:=F) (a:=a) (T:=S)
  have b := (y.fst.seq (paid_pack (F:=F) (fun i => (a i).1) v t)).pair y.snd
  exact b.fst.snd.snd.fst.pair (b.seq ((Readout.paid_result d
    (fun i => (pack (a i).1,(a i).2)) s h).mono r))

end NR15.Root.Slice
