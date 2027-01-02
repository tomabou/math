import NR15.Root.SignCounts
import NR15.Root.GuideBill
import NR15.Root.VistaPay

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

structure Shape (w : Rack I F) (G : Finset I) (lo hi : ℕ) (J₁ J₂ : Net.Plan) : Prop where
  foot : Foot w
  loc : Located w
  pos : 2 ≤ lo
  cap : hi ≤ w.width
  cuts : ∀ i ∈ w.pegs, lo ≤ w.first i → w.first i < hi → w.first i = lo
  wide : w.width ≤ Fintype.card I+2
  thin : lo ≤ Loom.quota G+2
  first : J₁.length ≤ Loom.quota G
  second : J₂.length ≤ Fintype.card I
  pairs₁ : ∀ u ∈ J₁, u.1 ∈ w.via ∧ u.2 = w.ptr u.1
  pairs₂ : ∀ u ∈ J₂, u.1 ∈ w.via ∧ u.2 = w.ptr u.1
  core : ∀ u ∈ J₂, w.root u.1 ≤ lo
  before : ∀ a ∈ J₂, ∀ b ∈ J₁, b.1 < a.2 ∧ b.2 < a.2

variable (shape : Shape w G lo hi J₁ J₂)
include shape s p₀ st pg timeline mark₀

theorem Shape.trim (p : n ≤ 8*(N+1)) :
    Trim w G χ art n J₁ J₂ := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,p,shape.first,shape.second⟩

  · change len z₀ ≤ _
    exact st.len.le.trans shape.wide
  · change BW+1 ≤ _
    omega
  · change cut₀ ≤ _
    have := shape.thin
    omega
  · change PW+1 ≤ _
    omega
  have y := located_guide s p₀ st shape.foot pg timeline mark₀ shape.loc shape.pos shape.cap shape.cuts
  apply (y.bill st).trans
  have t : BW ≤ N := card_le_univ _
  have := shape.wide
  omega

omit p₀ st timeline mark₀ in
theorem Shape.room : w.free + (base₀).lead.card ≤ 8*(N+1) := by
  have v := (card_le_card (show (base₀).lead ⊆ all₀ from subset_union_left)).trans
    (Venue.indices pg.book.venue)
  have := shape.wide
  unfold Rack.free
  omega

theorem Shape.pair : PairPlan w K f art J₁ J₂ := by
  refine ⟨graded_big s p₀ st shape.foot pg,graded_small s p₀ st shape.foot pg timeline mark₀,
    ⟨shape.pairs₁,?_⟩,⟨shape.pairs₂,?_⟩,shape.foot.outer,shape.before⟩
  · intro u m
    obtain ⟨h,e⟩ := shape.pairs₁ _ m
    have p : (large art).1 = w.width := st.len
    rw [p,e]
    exact ⟨(s.root.low _ (s.inside h)).trans_lt (mem_Ico.mp h).2,(s.starts _ (s.inside h)).2.1,
      (s.starts _ (s.pointer _ h)).2.1⟩
  intro u m
  obtain ⟨h,e⟩ := shape.pairs₂ _ m
  have x := s.inside h
  have p : (small art).1 = min (lo+1) w.width := by change cut₀ = _; rw [st.len]
  rw [p,e,shape.foot.left _ h]
  have v := lt_min (Nat.lt_succ_of_le (shape.core _ m)) ((s.root.low _ x).trans_lt (mem_Ico.mp h).2)
  have q := (s.copy _ x).1.symm.le.trans ((s.starts _ (s.root.mem _ x)).2.2.trans v.le)
  exact ⟨v,q,q⟩

end NR15.Root.Roll
