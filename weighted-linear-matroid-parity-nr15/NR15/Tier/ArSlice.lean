import NR15.Tier.ArPlan
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Hull
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u v r z x y : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}
local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ
local notation "fin" => Runs.tip D
local notation "stamp" => level n κ
local notation "markedAt" => Reel.flagged κ μ
local notation "wt" => lengthAt (Γ)
local notation "costOf" => beginAt (Γ)
local notation "price0" => localAt (Γ) P


abbrev Piece := ℕ × ℕ × ℕ
abbrev Layers := ℕ × Mem Piece

def block (l : Layers) (j : ℕ) := (l.2 j).1
def start (l : Layers) (j : ℕ) := (l.2 j).2.1
def stop (l : Layers) (j : ℕ) := (l.2 j).2.2
variable {L : Layers}
local notation "src" => block L
local notation "lo₀" => start L
local notation "hi₀" => stop L

def ActiveAt (κ : Replace.Packet F) (μ : Fin n → Prop) (q k : ℕ) :=
  Reel.flagged κ μ k ∧ level n κ k = q

structure Layered (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (μ : Fin n → Prop) (q : ℕ) (L : Layers) : Prop where
  source : ∀ k < L.1, block L k < D.1
  strict : ∀ k l, k < l → l < L.1 → block L k < block L l
  nonempty : ∀ k < L.1, start L k ≤ stop L k
  exact : ∀ k < L.1, ∀ l, start L k ≤ l ∧ l ≤ stop L k ↔
    cut D (block L k) ≤ l ∧ l < cut D (block L k+1) ∧ ActiveAt κ μ q l
  locate : ∀ t < D.1, ∀ l, cut D t ≤ l → l < cut D (t+1) → ActiveAt κ μ q l →
    ∃ k < L.1, block L k = t

def record (n : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (m : Mem Bool) (q t : ℕ) : Piece :=
  (t,boundary n κ D m q t,boundary n κ D m (q+1) t - 1)

def layers (n : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (m : Mem Bool) (q : ℕ) : Layers :=
  let a := sources n κ D m q
  (a.1,tab (0,0,0) a.1 fun j => record n κ D m q (a.2 j))

theorem Given.layers_ok (h : Given n d N H Q κ D p₀ μ m) (q : ℕ) :
    Layered κ D μ q (layers n κ D m q) := by
  let a := sources n κ D m q
  let b := boundary n κ D m
  let c := layers n κ D m q
  have p : Lists (Active n κ D m q) D.1 a := enumerate_spec _ _
  have f (k) (u : k < c.1) :
      block c k = a.2 k ∧ start c k = b q (a.2 k) ∧ stop c k = b (q+1) (a.2 k)-1 := by
    have e : c.2 k = record n κ D m q (a.2 k) := tab_in (0,0,0) (fun j => record n κ D m q (a.2 j)) u
    rw [block,start,stop,e]
    exact ⟨rfl,rfl,rfl⟩
  have z₀ (k) (u : k < c.1) : b q (a.2 k) < b (q+1) (a.2 k) := of_decide_eq_true (p.valid k u).2
  constructor
  · intro k u
    rw [(f k u).1]
    exact (p.valid k u).1
  · intro k l u v
    rw [(f k (u.trans v)).1,(f l v).1]
    exact Pages.enum_lt (Active n κ D m q) D.1 u v
  · intro k u
    rw [(f k u).2.1,(f k u).2.2]
    exact Nat.le_sub_one_of_lt (z₀ k u)
  · intro k u l
    rw [(f k u).2.1,(f k u).2.2,(f k u).1]
    have y := z₀ k u
    exact (show b q (a.2 k) ≤ l ∧ l ≤ b (q+1) (a.2 k)-1 ↔
        b q (a.2 k) ≤ l ∧ l < b (q+1) (a.2 k) by omega).trans
      (h.between (p.valid k u).1 _ _)
  intro t u l v r w
  have z := (h.between u q l).mpr ⟨v,r,w⟩
  obtain ⟨k,g,e⟩ := p.all t u (decide_eq_true (z.1.trans_lt z.2))
  exact ⟨k,g,(f k g).1.trans e⟩

namespace Layered
variable (z₀ : Layered κ D μ q L)
include z₀

theorem first (w : k < L.1) :
    cut D (src k) ≤ lo₀ k ∧ lo₀ k < cut D (src k+1) ∧ ActiveAt κ μ q (lo₀ k) :=
  (z₀.exact k w _).mp ⟨le_rfl,z₀.nonempty k w⟩

theorem last (w : k < L.1) :
    cut D (src k) ≤ hi₀ k ∧ hi₀ k < cut D (src k+1) ∧ ActiveAt κ μ q (hi₀ k) :=
  (z₀.exact k w _).mp ⟨z₀.nonempty k w,le_rfl⟩

theorem le : L.1 ≤ D.1 := by
  rcases Nat.eq_zero_or_pos L.1 with a|a
  · omega
  have p (k : ℕ) (h : k < L.1) : k ≤ src k := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ i ih => exact (ih (by omega)).trans_lt (z₀.strict i _ (by omega) h)
  have a₀ := p (L.1-1) (by omega)
  have b₀ := z₀.source (L.1-1) (by omega)
  omega

variable (h : Given n d N H Q κ D p₀ μ m)
include h

theorem bound (u : k < L.1) : hi₀ k < κ.1 :=
  (z₀.last u).2.1.trans_le (h.blocks.upper (z₀.source _ u))

theorem ordered (z : k < l) (u : l < L.1) : hi₀ k < lo₀ l :=
  ((z₀.last (z.trans u)).2.1.trans_le
    (h.blocks.mono (z₀.strict _ _ z u) (z₀.source _ u).le)).trans_le (z₀.first u).1

theorem covers (r : t < κ.1) (a : ActiveAt κ μ q t) :
    ∃ k < L.1, lo₀ k ≤ t ∧ t ≤ hi₀ k := by
  obtain ⟨v,u,p,g⟩ := h.blocks.inside r
  obtain ⟨k,b,f⟩ := z₀.locate v u t p g a
  exact ⟨k,b,(z₀.exact _ b _).mpr (by rw [f];exact ⟨p,g,a⟩)⟩

theorem intervals (u : k < L.1) (v : lo₀ k ≤ t) (w : t ≤ r) (s : r ≤ hi₀ k) :
    tip t = tip r ∧ zone t ⊆ zone r := by
  have x₀ := (z₀.first u).1.trans v
  have y₀ := s.trans_lt (z₀.last u).2.1
  exact ⟨h.stable (z₀.source _ u) x₀ w y₀,h.inclusion (z₀.source _ u) x₀ w y₀⟩

end Layered
end NR15.Hull

