import NR15.Root.Album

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

variable {lo hi : ℕ}

local notation "base₀" => (Rack.sheet w K f)
local notation "all₀" => Loom.atlas (Rack.sheet w K f) (Rack.D w K f)
local notation "ink₀" => painted z₀ (Loom.atlas (Rack.sheet w K f) (Rack.D w K f))

variable (foot : Foot w)
local notation "N" => Fintype.card I
local notation "BW" => Finset.card (Spine.dark χ univ)
local notation "PW" => darkQuota χ G
local notation "R₀" => (Finset.card (Spine.dark χ univ)+1)
local notation "D₀" => (darkQuota χ G+1)
local notation "art" => picture z₀ lo hi (Finset.card (Spine.dark χ univ)+1) (darkQuota χ G+1)
local notation "cut₀" => min (lo+1) (len z₀)

variable {g₁ : Stack} {o : Mem ℕ} {order : Mem (ℕ × ℕ)} {M : Mem Stack}
  (pg : Programmed (I:=I) (F:=F) K owner f ρ G e o (w.R K f) (w.V K f) (w.X K f) (w.D K f) w.vec w.label
    (w.sheet K f) p (J₁++J₂) W χ)
  (timeline : Index.Presents order 0 (J₁++J₂))
  (mark₀ : ∀ k ∈ G, lo ≤ w.first (chair order o e k) ∧ w.first (chair order o e k) < hi ∧
    w.width ≤ chair order o e k)

variable (shape : Shape w G lo hi J₁ J₂)

variable (unit₀ : Unitwise w e)
  (slot : ∀ i ∈ G, J₁.length ≤ o (e i))
  (arms : Stack.Lists g₁ (G.image e))
  (charge : Cold g₁ o)
  (mail : Folders e owner w.label M)
  (pc₀ : pre.1.1 ≤ Loom.quota G * q) (pc₁ : pre.2.1 ≤ darkQuota χ G * q)

local notation "form₀" => album z₀ lo hi v₁ f₁ pre b g₁ o order (List.length J₁) (List.length J₂) M
local notation "h₀" => (logFactor (Fintype.card I+1)+4)
local notation "n₀" => (8*(Fintype.card I+1))
local notation "limit₀" => (q+1+1600*(logFactor (Fintype.card I+1)+4+1))*TF.mass G χ
local notation "source₀" => file z₀ (picture z₀ lo hi (Finset.card (Spine.dark χ univ)+1) (darkQuota χ G+1))
  v₁ f₁ pre (logFactor (Fintype.card I+1)+4) (8*(Fintype.card I+1)) b g₁ o order
  (List.length J₁) (List.length J₂) M

theorem height (n : ℕ) : 8*(n+1) < 2^(logFactor (n+1)+4) := by
  have x : n+1+2 < 2^(logFactor (n+1)+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [show logFactor (n+1)+4 = logFactor (n+1)+1 + 3 from rfl,pow_add]
  omega

include store₀ arms

theorem band_size : (band v₁ g₁).1 = (Spine.dark χ G).card := by
  have d := DNS.Chain.take_lists arms (shade v₁)
  have h : (G.image e).filter (fun j => shade v₁ j = true) = (Spine.dark χ G).image e := by
    ext i
    simp only [Spine.dark,mem_filter,mem_image]
    constructor
    · rintro ⟨⟨k,t,rfl⟩,q⟩
      exact ⟨k,⟨t,(store₀.color k).symm.trans q⟩,rfl⟩
    rintro ⟨k,⟨t,q⟩,rfl⟩
    exact ⟨⟨k,t,rfl⟩,(store₀.color k).trans q⟩
  exact d.2.trans ((congrArg Finset.card h).trans (card_image_of_injective _ store₀.inj))

theorem view_eq : window (form₀,chart form₀) = (z₀, (lo,hi), R₀,D₀) := by
  change (z₀, (lo,hi), (band v₁ (source v₁)).1+1, (band v₁ (source v₁)).1-(band v₁ g₁).1+1)
    = _
  rw [band_size store₀ store₀.all,band_size store₀ arms]
  rfl

theorem chart_le : chartCost form₀+1 ≤ limit₀ := by
  change (source v₁).1 + g₁.1 + logFactor ((source v₁).1+1) + 1 ≤ _
  rw [store₀.len,arms.2,card_image_of_injective _ store₀.inj]
  have p : G.card ≤ N := card_le_univ _
  have t : N+1 ≤ TF.mass G χ :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_add_right ..)
  apply le_trans _ (Nat.mul_le_mul_left _ t)
  ring_nf
  omega

include st shape
theorem fuel_le : fuel (window (form₀,chart form₀)) + 1 ≤ limit₀ := by
  rw [view_eq store₀ arms]
  change 2*len z₀ + (BW+1) + 1 ≤ _
  rw [st.len]
  have d : BW ≤ N := card_le_univ _
  have p := shape.wide
  have t : N+1 ≤ TF.mass G χ :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_add_right ..)
  apply le_trans _ (Nat.mul_le_mul_left _ t)
  ring_nf
  omega

include p₀ s token rd pg timeline mark₀ unit₀ slot charge mail pc₀ pc₁

set_option maxHeartbeats 1800000 in
theorem play_album :
    ∃ out L t, (play F).Runs form₀ out limit₀ ∧
      Tendered K owner f ρ G e χ price a pre L t out := by
  have y := located_guide s p₀ st shape.foot pg timeline mark₀ shape.loc shape.pos shape.cap shape.cuts
  have z := run_kit store₀ token rd s p₀ st (y.vista s st) (fun _ => y.sent st)
    unit₀ (shape.pair s p₀ st pg timeline mark₀) pg slot timeline arms charge mail
    (shape.room s pg) (height N) (fun _ => reserved s st pg timeline mark₀)
    (shape.trim s p₀ st pg timeline mark₀ le_rfl) pc₀ pc₁
  obtain ⟨out,L,t,u,d⟩ := z
  have a₁ : view (window (form₀,chart form₀)) = art := by rw [view_eq store₀ arms]; rfl
  have a₂ : loadFile ((form₀,chart form₀),art) = source₀ := by
    change file z₀ art v₁ f₁ pre (logFactor ((source v₁).1+1)+4)
      (8*((source v₁).1+1)) b g₁ o order (List.length J₁) (List.length J₂) M = _
    rw [store₀.len]
  exact ⟨out,L,t,⟨(form₀,chart form₀),⟨rfl,rfl,chart_le store₀ arms⟩,
    ((form₀,chart form₀),art),⟨rfl,a₁.symm,fuel_le store₀ st shape arms⟩,
    source₀,⟨a₂.symm,Job.pos _ u⟩,u⟩,d⟩

end NR15.Root.Roll
