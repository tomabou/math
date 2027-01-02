import NR15.Root.RollObtain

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

include s st vs p₀ g₀ sent

omit s st vs p₀ g₀ sent in
theorem ori (t : i ∈ Index.origin ids spare d) : i ∈ w.pegs := by
  cases d
  · exact Rack.peg (mem_inter.mp t).2
  exact Rack.occ t

theorem stripes (h₀ : w.width < 2^h) :
    Index.Stripes ids spare σ (intervals y) h := by
  have width : Index.width σ = w.width := vs.large
  refine ⟨width.trans_lt h₀,?_,?_,?_,fun _ m => tab_in _ _ m,?_,?_⟩
  · exact (show 0 < 2 by decide).trans_le (s.min.trans_eq width.symm)
  · exact fun _ t => (by decide : ¬ 1 < 0) (s.bounded _ (ori t)).1
  · intro d i _
    cases d
    · exact ticks_at s p₀ st vs g₀ sent
    exact marked_at s p₀ st vs g₀ sent
  · exact fun _ m => (vs.desc _ m).trans_eq width.symm
  intro i m d j t
  obtain ⟨e,q,z⟩ := mem_filter.mp t
  change rank y j = i at z
  subst i
  have u : j ∈ w.via := mem_Ico.mpr ⟨(s.bounded _ (ori e)).1,q.trans_eq width⟩
  exact vs.reach _ u m

theorem installed : Index.PreUnits ids spare σ (vf) heads₀ blue₀ := by
  refine ⟨heads_eq s p₀ st vs g₀ sent,fun i m => ?_⟩
  obtain ⟨p,d⟩ := lead_at s p₀ st vs g₀ sent m
  rw [d]
  refine ⟨⟨personal vs,?_,le_rfl,?_,fun _ _ t =>
    prior_get s p₀ st vs g₀ sent p (ori t)⟩,?_⟩
  · change paint i = true → ∀ j, (cell₀ i).1 ≤ j → tab 0 (dim i) (bodyDot box₀ i) j = 0
    intro c j v
    exact tab_out _ _ (by simpa [bodyLen,c] using v)
  · change Δ.1 (wire z₀ i).1 = w.baseRow K f i 0
    rw [st.wire,g₀.base _ p]
  change (wire z₀ i).2.1 = (w.wire i).2.1
  rw [st.wire]

theorem axes : Index.Axes ids spare σ (vf) blue₀ := by
  refine ⟨fun _ m => (mem_Ico.mp (mem_inter.mp m).1).2.trans_eq vs.large.symm,?_,?_⟩
  · intro i m l
    obtain ⟨p,t⟩ := lead_at s p₀ st vs g₀ sent m
    have v : i ∈ w.via := mem_Ico.mpr ⟨(s.bounded _ p).1,l.trans_le (Booth.top s)⟩
    rw [t,localSize,ite_eq_right (Bool.eq_false_iff.mp (vs.clip _ v))]
    exact ⟨rfl,by rw [show Index.cut (sch (large y),prior box₀ i).2 = (localSize y i).1 by rfl,localSize,ite_eq_right (Bool.eq_false_iff.mp (vs.clip _ v))]; rfl⟩
  intro i m _ j q z c
  apply le_of_not_gt
  intro t
  have u := (mem_inter.mp q).1
  have p := congrArg Prod.fst (p₀.contact s (lead_at s p₀ st vs g₀ sent m).1 z)
  have y₀ := (vs.shade _ u).mp t
  have l := (mem_Ico.mp u).1
  change (w.wire i).2.1 = true at c
  simp [terms,c,Rack.line,Rack.revTone,y₀,show j ≠ 0 by omega] at p

end NR15.Root.Roll
