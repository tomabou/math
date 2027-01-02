import NR15.Root.RollDark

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

def tax (z : Strip) (y : Vista) (i : ℕ) :=
  (localSize y i).2 + 1 + bodyLen z y i

def listCost (y : Vista) (n r p d : ℕ) :=
  n * (2*(small y).2+1) + p * (2*(large y).2) +
  (r * (small y).1 + d * (large y).1)

theorem countWide (A : Finset ℕ) (y : Vista) (t : Size → ℕ) :
    ∑ i ∈ A, t (localSize y i) ≤ A.card * t (small y) + (exterior y A).card * t (large y) := by
  have z : ∑ i ∈ A, t (localSize y i) ≤
      ∑ i ∈ A, (t (small y) + if close y i = false then t (large y) else 0) := by
    refine sum_le_sum fun i _ => ?_
    unfold localSize
    cases close y i <;> simp
  apply z.trans
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const]
  simp [exterior]

theorem tax_le (A : Finset ℕ) :
    ∑ i ∈ A, tax z₀ y i ≤ listCost y A.card (painted z₀ A).card
      (exterior y A).card (exterior y (painted z₀ A)).card := by
  have p (i) : tax z₀ y i ≤ 2*(localSize y i).2 + 1 +
      (if color z₀ i then (localSize y i).1 else 0) := by
    unfold tax bodyLen
    split <;> omega
  refine (sum_le_sum (fun i _ => p i)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,sum_const,←sum_filter]
  have q := countWide A y (fun u => 2*u.2)
  have r := countWide (painted z₀ A) y Prod.fst
  rw [listCost,mul_add,mul_one]
  simp only [nsmul_eq_mul,mul_one,Nat.cast_id]
  exact Nat.add_le_add (by omega) r

include pg p₀ st timeline reserve

theorem taxes : ∑ i ∈ all₁, tax z₀ y i ≤ listCost y N₀ B₀ (Loom.quota G) (darkQuota χ G) := by
  apply (tax_le _).trans
  have w₁ := Venue.indices pg.book.venue
  have w₂ := dark_count p₀ st pg
  have w₃ := outside_bound p₀ st pg timeline reserve
  have w₄ := outside_dark p₀ st pg timeline reserve
  unfold listCost
  exact Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_right _ w₁) (Nat.mul_le_mul_right _ w₃))
    (Nat.add_le_add (Nat.mul_le_mul_right _ w₂) (Nat.mul_le_mul_right _ w₄))

theorem digits :
    digitCost z₀ y (size z₀) ≤ 1 + size z₀ + listCost y N₀ B₀ (Loom.quota G) (darkQuota χ G) := by
  have p (i) : (if mark z₀ i then dim i + 1 else 1) ≤
      1 + if mark z₀ i then tax z₀ y i else 0 := by
    unfold tax
    split <;> omega
  unfold digitCost
  rw [add_assoc]
  refine Nat.add_le_add_left ((sum_le_sum fun i _ => p i).trans ?_) _
  rw [sum_add_distrib,sum_const,card_range,← sum_filter,nsmul_eq_mul,mul_one,Nat.cast_id]
  exact Nat.add_le_add_left ((sum_le_sum_of_subset (all_marked st)).trans
    (taxes p₀ st pg timeline reserve)) _

end NR15.Root.Roll
