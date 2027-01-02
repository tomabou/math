import NR15.Root.LevelCal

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

structure Pointers (w : Rack I F) (a b : ℕ) : Prop where
  base : 2 ≤ a
  top : b ≤ w.width
  first : ∀ i ∈ Ico a b, w.first i = a
  shape : (∀ i ∈ Ico a b, w.ptr i = 2*w.width-b) ∨
    (∀ i ∈ Ico a b, w.ptr i = 2*w.width-(i+1))
  cuts : ∀ i ∈ w.pegs, a ≤ w.first i → w.first i < b → w.first i = a

def Located (w : Rack I F) :=
  ∀ i ∈ w.via, ∃ a b, i ∈ Ico a b ∧ Pointers w a b

variable (slice : Pointers w a b) (loc : Located w)

include slice
theorem Pointers.via (u : i ∈ Ico a b) : i ∈ w.via :=
  mem_Ico.mpr ⟨slice.base.trans (mem_Ico.mp u).1,(mem_Ico.mp u).2.trans_le slice.top⟩

include s st
theorem Pointers.shape_at (u : i ∈ Ico a b) :
    anchor z₀ i ≤ i ∧ anchor z₀ i ∈ Ico a b ∧ w.ptr (anchor z₀ i) = w.ptr i ∧
    i < edge z₀ (anchor z₀ i) ∧ edge z₀ (anchor z₀ i) ≤ b ∧
    ∀ j ∈ Ico (anchor z₀ i) (edge z₀ (anchor z₀ i)), anchor z₀ j = anchor z₀ i := by
  have v (j) (t : j ∈ Ico a b) : anchor z₀ j = if w.ptr a = w.ptr j then a else j := by
    have p := slice.via t
    have q : a ∈ Ico a b := mem_Ico.mpr ⟨le_refl _,(mem_Ico.mp t).1.trans_lt (mem_Ico.mp t).2⟩
    rw [anchor,st.low _ (s.inside p),slice.first _ t,st.ptr _ p,st.ptr _ (slice.via q)]
  obtain ⟨p,q⟩ := mem_Ico.mp u
  have t := slice.top
  have r : a ∈ Ico a b := mem_Ico.mpr ⟨le_refl _,p.trans_lt q⟩
  rcases slice.shape with h|h
  · have eq (j) (t : j ∈ Ico a b) : anchor z₀ j = a := by
      rw [v _ t,h _ t,h _ r,ite_eq_left rfl]
    have end₀ : edge z₀ a = b := by rw [edge,st.len,st.ptr _ (slice.via r),h _ r]; omega
    rw [eq _ u,end₀]
    exact ⟨p,r,(h _ r).trans (h _ u).symm,q,le_rfl,eq⟩
  have eq : anchor z₀ i = i := by
    rw [v _ u,h _ u,h _ r]
    split <;> omega
  have end₀ : edge z₀ i = i+1 := by rw [edge,st.len,st.ptr _ (slice.via u),h _ u]; omega
  rw [eq,end₀]
  refine ⟨le_rfl,u,rfl,Nat.lt_succ_self _,q,?_⟩
  intro j m
  have := mem_Ico.mp m
  rwa [show j = i by omega]

structure Bracketed (w : Rack I F) (z : Strip) (j : ℕ) : Prop where
  left : anchor z j ≤ j
  top : j < edge z (anchor z j)
  cap : edge z (anchor z j) ≤ w.width
  own : anchor z j ∈ w.via
  printed : emit z (anchor z j) = color z (ptr z j)
  link : w.ptr (anchor z j) = w.ptr j
  next : ∀ k ∈ w.pegs, anchor z j < w.first k → j < w.first k
  unique : ∀ k ∈ Ico (anchor z j) (edge z (anchor z j)), anchor z k = anchor z j

omit slice
include loc

theorem Located.box (m : i ∈ w.via) : Bracketed w z₀ i := by
  obtain ⟨a,b,u,sl⟩ := loc _ m
  obtain ⟨p,t,q,y,v,d⟩ := sl.shape_at s st u
  have h := sl.via t
  refine ⟨p,y,v.trans sl.top,h,?_,q,?_,d⟩
  · have e := d _ (mem_Ico.mpr ⟨le_rfl,p.trans_lt y⟩)
    have g : 1 < anchor z₀ i := (mem_Ico.mp h).1
    simp only [emit,e,g,st.ptr _ h,q,st.ptr _ m,decide_true,Bool.true_and]
  intro k a₁ a₂
  by_contra! r
  have x := sl.cuts k a₁ ((mem_Ico.mp t).1.trans a₂.le)
    (r.trans_lt (mem_Ico.mp u).2)
  exact a₂.not_ge (x.le.trans (mem_Ico.mp t).1)

end NR15.Root.Roll
