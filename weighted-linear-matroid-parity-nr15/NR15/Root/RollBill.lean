import NR15.Root.RollBounds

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

set_option maxHeartbeats 1500000

theorem packet_bound {N r p d B : ℕ}
    (l : pre.1.1 ≤ p*B) (u : pre.2.1 ≤ d*B) :
    packetCost pre N r ≤ (B+1)*units N r p d := by
  unfold packetCost
  refine le_trans (b:=1+N+p*B*(r+1)+d*B*N) (by gcongr) ?_
  unfold units
  ring_nf
  omega

theorem small_base {N r p d B l₁ l₂ l₃ l₄ l₅ l₆ : ℕ}
    (v : l₁ ≤ (B+1)*units N r p d)
    (d₀ : l₂ ≤ 1+l₃+12*units N r p d) (m : l₃ ≤ 8*(N+1)) (q : l₄ ≤ 2*r+2)
    (j : l₅ ≤ N) (k : l₆ ≤ 8*(N+1))
    (v₀ : l ≤ 8*(h+1)*(12*units N r p d)) :
    l₁ + l₂ + l₃ + l₄ + 1 +
      (3+l₃+l₅+(1+2*(h+1))*l₆+l+2+l+l₃)
      ≤ (B+1)*units N r p d + 500*(h+1)*units N r p d := by
  have t := Nat.mul_le_mul_left (1+2*(h+1)) k
  unfold units at *
  ring_nf at t v₀ v d₀ ⊢
  omega

structure Trim (w : Rack I F) (G : Finset I) (χ : I → Bool)
    (y : Vista) (r : ℕ) (J₁ J₂ : Net.Plan) : Prop where
  width : Sizes y (Fintype.card I) (Spine.dark χ univ).card (Loom.quota G) (darkQuota χ G)
  hall : Index.billRows (intervals y) (large y).2 ≤ 8*(Fintype.card I+1)
  scale : r ≤ 8*(Fintype.card I+1)
  first : J₁.length ≤ Loom.quota G
  second : J₂.length ≤ Fintype.card I

variable (trim : Trim w G χ y n J₁ J₂)
    (pc₀ : pre.1.1 ≤ Loom.quota G * q)
    (pc₁ : pre.2.1 ≤ darkQuota χ G * q)
local notation "limit₀" => (q+1+1600*(h+1))*TF.mass G χ

include s p₀ st vs g₀ sent pg timeline room reserve trim pc₀ pc₁

theorem roll_bill : setup₀ + (fee₀) ≤ limit₀ := by
  have p₁ : (heads₀).1 ≤ N₀ := by
    rw [(heads_eq s p₀ st vs g₀ sent).2]
    exact (card_le_card (show (vf).lead ⊆ all₁ from subset_union_left)).trans (Venue.indices pg.book.venue)
  have l := list_cost trim.width
  have u := (digits p₀ st pg timeline reserve).trans (Nat.add_le_add_left l _)
  have m := (archive (h:=h) s p₀ st vs g₀ sent pg timeline reserve).trans
    (Nat.mul_le_mul_left _ l)
  have c : size z₀ ≤ 8*(N₀+1) := by
    rw [size_eq st]
    exact ((Nat.le_add_right _ _).trans room).trans trim.scale
  have x := small_base (packet_bound (N:=N₀) (r:=B₀) pc₀ pc₁)
    u c trim.width.thick p₁ trim.hall m
  have a : Index.width σ ≤ N₀+3 := trim.width.tall.trans (Nat.le_succ _)
  have v := issue_cost (h:=h) (τ₀:=τ) trim.scale trim.first trim.second a
    trim.width.low trim.width.thick trim.width.thin (Nat.sub_le ..)
  change setup₀ + (_ + _) ≤ _ * units N₀ B₀ (Loom.quota G) (darkQuota χ G)
  rw [←add_assoc,show q+1+1600*(h+1) = (q+1+500*(h+1))+1100*(h+1) by omega,
    add_mul _ (1100*_)]
  refine Nat.add_le_add ?_ v
  rw [add_mul]
  unfold setupCost Index.prepareFee Index.setFee
  rw [← show size z₀ = (vf).free from size_eq st]
  exact x

end NR15.Root.Roll
