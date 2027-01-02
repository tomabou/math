import NR15.Root.Raised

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

def painted (z : Strip) (U : Finset ℕ) := U.filter fun i => color z i
def exterior (y : Vista) (U : Finset ℕ) := U.filter fun i => close y i = false

include pg p₀ st

theorem dark_count : (painted z₀ all₁).card ≤ B₀ := by
  let S := painted z₀ all₁
  let f₀ : ↥S → ↥(all₁) := fun i => ⟨i, (mem_filter.mp i.property).1⟩
  have h : Function.Injective f₀ := fun _ _ a => Subtype.ext (congrArg (fun u : ↥(all₁) => u.val) a)
  have l := (Venue.free pg.book.venue).comp f₀ h
  rw [← Fintype.card_coe]
  apply shadow_count l
  intro i j t
  by_contra q
  have y : χ j = (w.wire i).2.1 :=
    congrArg Prod.fst (p₀.wire i (at_peg pg (f₀ i).property) j q)
  have u : color z₀ i = true := (mem_filter.mp i.property).2
  rw [color,st.wire] at u
  exact t (mem_filter.mpr ⟨mem_univ _,y.trans u⟩)

include timeline
theorem dark_heavy (m : k₀ ∈ dark χ G) :
    place₀ k₀ ∈ painted z₀ all₁ := by
  obtain ⟨v,u⟩ := mem_filter.mp m
  obtain ⟨q,d⟩ := allocated pg timeline v
  refine mem_filter.mpr ⟨q,?_⟩
  rw [color,st.wire]
  have h := p₀.wire _ (at_peg pg q) k₀ (by rw [d.root]; simp [axis])
  exact (congrArg Prod.fst h).symm.trans u

variable (reserve : ∀ k ∈ G, close y (chair order o e k) = true)
include reserve

omit p₀ st pg timeline in
theorem no_close {V₀ : Finset ℕ} (m : i ∈ exterior y V₀) :
    i ∈ V₀ \ G.image (place₀) := by
  obtain ⟨u,r⟩ := mem_filter.mp m
  refine mem_sdiff.mpr ⟨u,fun k => ?_⟩
  obtain ⟨j,v,rfl⟩ := mem_image.mp k
  exact Bool.noConfusion (r.symm.trans (reserve j v))

theorem outside_bound : (exterior y all₁).card ≤ Loom.quota G := by
  apply (card_le_card (show exterior y all₁ ⊆ all₁ \ G.image (place₀) from
    fun _ m => no_close reserve m)).trans
  apply allot _ _ (distinct pg timeline)
  exact (card_le_card (union_subset (Subset.refl _) (image_subset_iff.mpr
    fun _ h => (allocated pg timeline h).1))).trans (Venue.indices pg.book.venue)

theorem outside_dark : (exterior y (painted z₀ all₁)).card ≤ darkQuota χ G := by
  have m := distinct pg timeline
  have sub : dark χ G ⊆ G := filter_subset .. 
  have small : exterior y (painted z₀ all₁) ⊆ painted z₀ all₁ \ (dark χ G).image (place₀) := by
    intro i u
    have l := mem_sdiff.mp (no_close reserve u)
    exact mem_sdiff.mpr ⟨l.1,fun y => l.2 (image_mono _ sub y)⟩
  apply (card_le_card small).trans
  apply allot _ _ (m.mono sub)
  exact (card_le_card (union_subset (Subset.refl _) (image_subset_iff.mpr
    fun _ h => dark_heavy p₀ st pg timeline h))).trans (dark_count p₀ st pg)

end NR15.Root.Roll
