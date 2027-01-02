import NR15.Root.RollTax
import NR15.Root.RollServe
import NR15.Root.Entrance

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Roll
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Booth NR15.Root.Loom NR15.DP NR53.Skew Matrix Module
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {v : ℕ → I → F} {f g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {K : Matrix I I F} {owner : I → I} {ρ : I → ℕ} {G : Finset I} {e : I → ℕ}
    {X D V R : Finset ℕ} {S T Q U : Finset I}
    {J J₁ J₂ : Net.Plan} {B : Block I F} {W : Stages I F} {Y : Sequence I F}

variable {w : Rack I F}

open DNS DNS.Spine
open NR15.Root.Index (Schema device)
variable {v₁ : Seed F} {f₁ : Mem F} {pre : Leads F} {C : Wires.Code F}
    {Δ : Mem F × Grid F} {j₀ k₀ : I}

variable (store₀ : Stored K owner e χ v₁) (token : ∀ i, f₁ (e i) = f i)
  (rd : Reading pre a b w.wire w.pegs w.vec e χ)
  (s : Framed w) (s₁ : Stars K owner) (p₀ : Painted w K f χ price b)

variable {z₀ : Strip} {y : Vista} (st : StripAt w z₀) (vs : VistaAt w K f y)
    (g₀ : Gauged w K f Δ)
local notation "box₀" => ((z₀,y,Δ) : Lens F)
local notation "paint" => color z₀
local notation "cell₀" => localSize y

variable (sent : ∀ j ∈ w.via, rank y j < (large y).2 → sentry y (rank y j) ≠ 0)
local notation "dim" => bodyLen z₀ y

local notation "pages" => make box₀
local notation "vf" => Rack.sheet w K f
local notation "ids" => Rack.X w K f
local notation "spare" => Rack.D w K f
local notation "visible" => Rack.named w K f


local notation "pos₀" => links z₀ pages
local notation "idle₀" => stamp z₀ pages
local notation "blue₀" => seats z₀ y pages
local notation "heads₀" => heads z₀ pages
local notation "sch" => schema z₀ y pages
local notation "σ" => schema z₀ y pages (large y)
local notation "τ" => schema z₀ y pages (small y)

variable {g₁ : Stack} {o : Mem ℕ} {order : Mem (ℕ × ℕ)} {M : Mem Stack}
  (unit₀ : Unitwise w e)
  (w₀ : PairPlan w K f y J₁ J₂)
  (pg : Programmed (I:=I) (F:=F) K owner f ρ G e o (w.R K f) (w.V K f) (w.X K f) (w.D K f) w.vec w.label
    (w.sheet K f) p (J₁++J₂) W χ)
  (slot : ∀ i ∈ G, J₁.length ≤ o (e i))
  (timeline : Index.Presents order 0 (J₁++J₂))
  (arms : Stack.Lists g₁ (G.image e))
  (charge : Cold g₁ o)
  (mail : Folders e owner w.label M)
  (room : w.free + (w.sheet K f).lead.card ≤ n)
  (height : n < 2^h)
local notation "infile" => file z₀ y v₁ f₁ pre h n b g₁ o order (List.length J₁) (List.length J₂) M
local notation "order₀" => Index.shipment h σ (ceiling ids) (Sheet.free (vf))
  pos₀ (intervals y) heads₀ blue₀
local notation "launch" => requisition order₀ (Rack.wire w) b g₁ o n idle₀ order
    (List.length J₁) (List.length J₂) τ pre M
local notation "N₀" => Fintype.card I
local notation "B₀" => Finset.card (Spine.dark χ univ)
local notation "setup₀" => setupCost pre z₀ y N₀ B₀
local notation "fee₀" => Index.prepareFee h (Sheet.free (vf)) σ (intervals y) heads₀ blue₀ +
    issueCost h n 0 σ τ N₀ B₀ (Loom.quota G)
    (darkQuota χ G) (List.length J₁) (List.length J₂)

local notation "all₁" => Loom.atlas (vf) spare
local notation "place₀" => chair order o e
local notation "mark₀" => (Finset.filter (fun i => mark z₀ i) (range (size z₀)))

variable (reserve : ∀ k ∈ G, close y (chair order o e k) = true)

include s p₀ st vs g₀ sent

theorem light (d : i ∈ (vf).lead) :
    Index.lightFee h (blue₀ i) ≤ 8*(h+1)*tax z₀ y i := by
  rw [(lead_at s p₀ st vs g₀ sent d).2]
  change ((h+1) * (2*(cell₀ i).2+3) + 4*(h+1) *
    (Index.depth (sch (cell₀ i)) (paint i)+1)) ≤ _
  rw [Index.depth]
  change ((h+1) * (2*(cell₀ i).2+3) + 4*(h+1) * (dim i + 1)) ≤ _
  unfold tax
  rw [mul_comm 4 (h+1),mul_assoc (h+1),←mul_add,mul_comm 8 (h+1),mul_assoc (h+1)]
  exact Nat.mul_le_mul_left _ (by omega)

include pg timeline reserve
theorem archive :
    Index.feeTable h heads₀ blue₀ (heads₀).1 ≤
      8*(h+1)*listCost y N₀ B₀ (Loom.quota G) (darkQuota χ G) := by
  have v := heads_eq s p₀ st vs g₀ sent
  rw [Index.feeTable,v.sum (fun i => Index.lightFee h (blue₀ i))]
  have u := taxes p₀ st pg timeline reserve
  have l : (vf).lead ⊆ all₁ := subset_union_left
  refine (sum_le_sum (fun _ m => light s p₀ st vs g₀ sent m)).trans ?_
  rw [← mul_sum]
  exact Nat.mul_le_mul_left _ ((sum_le_sum_of_subset l).trans u)

end NR15.Root.Roll
