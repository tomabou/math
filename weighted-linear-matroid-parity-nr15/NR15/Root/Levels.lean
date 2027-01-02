import NR15.Root.GuideLine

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

def before (w : Rack I F) (U : Finset ℕ) (i : ℕ) :=
  U.filter fun j => w.first j < w.first i

def stampAt (w : Rack I F) (U : Finset ℕ) (z : Strip) (i : ℕ) :=
  2*(before w U i).card + (color z i).toNat

structure Foot (w : Rack I F) : Prop where
  outer : Outer w
  left : ∀ i ∈ w.via, w.first (w.ptr i) = w.first i

variable (foot : Foot w)
include s

theorem at_bottom (m : i ∈ w.pegs) (h : w.width ≤ i) : i ∈ all₀ := by
  by_cases q : i ∈ w.named K f
  · refine mem_union_left _ (mem_image.mpr ⟨i,q,?_⟩)
    exact (Rack.link q).trans (s.lone i m h)
  exact mem_union_right _ (mem_sdiff.mpr ⟨m,q⟩)

include foot
theorem at_pin (m : i ∈ w.via) : w.ptr i ∈ all₀ :=
  at_bottom s (s.pointer _ m) (foot.outer _ m)

omit s foot in
theorem stamps_lt (m : w.first j < w.first i) (v : k ∈ R) (t : w.first k = w.first j) :
    stampAt w R z₀ j < stampAt w R z₀ i := by
  have u : before w R j ⊂ before w R i := by
    refine ⟨fun _ z => mem_filter.mpr ⟨(mem_filter.mp z).1,((mem_filter.mp z).2.trans m)⟩,?_⟩
    intro b
    exact (mem_filter.mp (b (mem_filter.mpr ⟨v,t.trans_lt m⟩))).2.ne t
  have := card_lt_card u
  unfold stampAt
  cases color z₀ j <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega

include st p₀
omit foot in
theorem black_copy (m : i ∈ w.named K f) (h : color z₀ i = true) :
    w.root i ∈ ink₀ := by
  have g : w.root i ∈ all₀ := mem_union_left _ (mem_image.mpr ⟨i,m,Rack.link m⟩)
  refine mem_filter.mpr ⟨g,?_⟩
  rw [color,st.wire] at h ⊢
  obtain ⟨j,_,q⟩ := (mem_filter.mp m).2
  have a := s.heads.mem _ m
  have c := p₀.contact s (Rack.peg a) (show w.baseRow K f ((base₀).link i) j ≠ 0 from
      by rwa [s.copies m])
  rw [Rack.link m] at c
  exact (congrArg Prod.fst (c.trans (p₀.contact s (Rack.peg m) q).symm)).trans h

theorem upward (m : i ∈ w.X K f) (u : j ∈ w.X K f)
    (q : w.baseRow K f i j ≠ 0) :
    j < i ∧ stampAt w ink₀ z₀ j < stampAt w ink₀ z₀ i := by
  obtain ⟨t,z⟩ := mem_inter.mp u
  have e := (mem_Ico.mp t).1
  have x : j < w.first i := ((Rack.support q).resolve_left (by omega)).2
  have h := s.inside (mem_inter.mp m).1
  refine ⟨s.before h q,?_⟩
  have v := (s.starts _ (s.inside t)).2.2.trans_lt x
  by_cases g : color z₀ j = true
  · exact stamps_lt v (black_copy s p₀ st z g) (s.copy _ (s.inside t)).1
  by_cases b : color z₀ (w.ptr j) = true
  · exact stamps_lt v (mem_filter.mpr ⟨at_pin s foot t,b⟩) (foot.left j t)
  have p : color z₀ i = true := by
    rw [color,st.wire] at b ⊢
    have y := p₀.contact s h q
    rw [Rack.line,ite_eq_right (show j ≠ 0 by omega)] at y
    exact (congrArg Prod.fst y).trans (Bool.not_eq_eq_eq_not.mpr (Bool.eq_false_iff.mpr b))
  have y : before w ink₀ j ⊆ before w ink₀ i :=
    fun _ z => mem_filter.mpr ⟨(mem_filter.mp z).1,(mem_filter.mp z).2.trans v⟩
  have := card_le_card y
  simp only [stampAt,Bool.eq_false_iff.mpr g,p,Bool.toNat_true,Bool.toNat_false]
  omega

end NR15.Root.Roll
