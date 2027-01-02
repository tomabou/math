import NR15.Root.Levels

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

def early (w : Rack I F) (lo : ℕ) (X : Finset ℕ) := X.filter fun i => w.first i < lo

include s st pg timeline mark₀

theorem reserved (m : k₀ ∈ G) : close art (chair order o e k₀) = true := by
  have h := at_peg pg (allocated pg timeline m).1
  obtain ⟨u,v,t⟩ := mark₀ _ m
  change tab false (2*len z₀) _ _ = true
  rw [tab_in _ _ (show chair order o e k₀ < 2*len z₀ by rw [st.len]; exact (s.bounded _ h).2)]
  simp [shading,st.len,st.low _ h,u,v,t]

include p₀

theorem early_bound : (early w lo ink₀).card ≤ PW := by
  apply le_trans _ (outside_dark p₀ st pg timeline (fun _ => reserved s st pg timeline mark₀))
  apply card_le_card
  intro i m
  obtain ⟨p,l⟩ := mem_filter.mp m
  have h := at_peg pg (mem_filter.mp p).1
  refine mem_filter.mpr ⟨p,?_⟩
  change tab false (2*len z₀) _ _ = false
  rw [tab_in _ _ (show i < 2*len z₀ by rw [st.len]; exact (s.bounded _ h).2)]
  simp [shading,st.low _ h,l.not_ge]

include foot

omit pg timeline mark₀ in
theorem graded_view {t : Size}
    (h : ∀ i ∈ w.X K f, i < t.1 → (before w ink₀ i).card < t.2) :
    GradedView w K f t := by
  refine ⟨stampAt w ink₀ z₀,?_,fun _ m _ _ v q => upward s p₀ st foot m v q⟩
  intro i m l
  have := h _ m l
  unfold stampAt
  cases color z₀ i <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega

omit timeline mark₀ in
theorem graded_big : GradedView w K f (large art) := by
  apply graded_view s p₀ st foot
  intro i m l
  apply Nat.lt_succ_of_le
  exact (card_le_card (filter_subset ..)).trans (dark_count p₀ st pg)

theorem graded_small : GradedView w K f (small art) := by
  apply graded_view s p₀ st foot
  intro i m l
  have q : i ≤ lo := Nat.lt_succ_iff.mp (l.trans_le (show (small art).1 ≤ lo+1 from min_le_left ..))
  have h := (s.starts i (Rack.peg (mem_inter.mp m).2)).2.2.trans q
  apply Nat.lt_succ_of_le
  apply le_trans _ (early_bound s p₀ st pg timeline mark₀)
  exact card_le_card fun j x => mem_filter.mpr ⟨(mem_filter.mp x).1,
    (mem_filter.mp x).2.trans_le h⟩

end NR15.Root.Roll
