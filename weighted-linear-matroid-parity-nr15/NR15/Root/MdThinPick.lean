import NR15.Root.MdSkinPay
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Thin
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Fold
open NR53.Phys.Reader.Collect NR53.Phys.Reader.Collect.Balance NR53.Front.Pile
open NR15.Root.Slice NR53.Branched.Reduce
local notation "pt" => NR53.Postorder.Split.cut
variable {o : ℕ}

open NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested NR15.Root.Mid
variable {γ : Upper (Fin n)} {ρ : Fin n → Fin n} {χ : Fin n → Bool}

open NR53.Branched.Rescan.Period NR53.Branched.UpperFile
open NR53.Postorder.Split.Pages.LocalPath NR53.Wedge.Recover
open NR53.Wedge.Spin.Deferred.Nested.Cut

open NR53.Wedge.Spin.Deferred.Nested.Cut.Lens
open NR15.Root.Needles
variable {z : Lens F}
local notation "idx" => NR53.Wedge.Spin.Deferred.Nested.Cut.Lens.rank

variable {X Y : Grid F} {j₀ : ℕ} {M : ℕ}

open NR15.Root.Tidy
variable {b₀ m₀ : Mem Bool} {L : Hull.Layers}
local notation "pick₀" => unmarked n κ μ b₀ N H a
local notation "χ₀" => fun i : Fin n => b₀ i.val
def heldBy (κ : Replace.Packet F) (J : Ids) (k : ℕ) :=
  decide ((enumerate (fun i => (κ.2.1.2 k).2.2.2.2 (J.2 i)) J.1).1 = 0)

def screen (κ : Replace.Packet F) (m : Mem Bool) (J : Ids) :=
  tab false κ.1 fun k => m k && heldBy κ J k

def under (n N H a : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (b m₀ : Mem Bool) :=
  screen κ (Tidy.mask n N H a κ D b) (enumerate m₀ n)

def path (n N H a : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (b m₀ : Mem Bool) :=
  Slice.compressed n κ D p₀ (under n N H a κ D b m₀)

def trace (n N H a d : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (b m₀ : Mem Bool) (X : Grid F) :=
  push n d (path n N H a κ D p₀ b m₀) X

omit [NeZero n] in
theorem heldBy_iff (e : ∀ i : Fin n, m₀ i.val = true ↔ μ i) :
    heldBy κ (enumerate m₀ n) k = true ↔ ¬Reel.flagged κ μ k := by
  let J := enumerate m₀ n
  let g := fun i => (κ.2.1.2 k).2.2.2.2 (J.2 i)
  have y := enumerate_spec m₀ n
  have p := enumerate_spec g J.1
  rw [heldBy,decide_eq_true_eq]
  change (enumerate g J.1).1 = 0 ↔ _
  constructor
  · rintro w ⟨i,x,b⟩
    obtain ⟨l,u,v⟩ := y.all _ i.isLt ((e i).mpr b)
    have z : g l = true := by
      unfold g J
      rw [v]
      exact x
    obtain ⟨j,c,_⟩ := p.all _ u z
    exact (Nat.ne_of_gt (Nat.zero_lt_of_lt c)) w
  intro b
  by_contra w
  obtain ⟨l,x⟩ := p.valid 0 (Nat.pos_of_ne_zero w)
  obtain ⟨u,v⟩ := y.valid _ l
  exact b ⟨⟨_,u⟩,x,(e _).mp v⟩

theorem fresh (r : Raw n χ κ D p₀)
    (e : ∀ i : Fin n, m₀ i.val = true ↔ μ i) :
    Picked κ.1 D (pick₀) (under n N H a κ D b₀ m₀) := by
  refine r.picked ⟨?_⟩ ?_
  · intro t u x y z s v w h _ f
    have l := r.inclusion u (s.trans v) w h
    have k := h.trans_le (r.blocks.upper u)
    refine ⟨down _ (w.trans_lt k) _ k l f.1,?_⟩
    rintro ⟨i,a,g⟩
    exact f.2 ⟨i,l a,g⟩
  intro i b
  rw [under,screen,tab_in _ _ b,Bool.and_eq_true,upper_iff r i b,heldBy_iff e]
  rfl

theorem charged (r : Raw n (χ₀) κ D p₀) (v : Nearby (χ₀) κ D) (u : 0 < N)
    (e : Partition D (pick₀) L) (i : Fin n) :
    (Perch.stack (Hull.compact n κ L p₀) i).card ≤ 4*a+14 := by
  refine le_trans (card_le_card_of_injOn (block L) ?_ ?_) (low_slope r v u i a H)
  · intro k w
    obtain ⟨x,y⟩ := Perch.in_stack.mp w
    change k < L.1 at x
    rw [Hull.mask x] at y
    obtain ⟨s,b,g⟩ := e.last x
    exact mem_filter.mpr ⟨mem_range.mpr (e.source _ x),_,s,b,g.1,y⟩
  intro k w l z h
  have k₀ : k < L.1 := (Perch.in_stack.mp w).1
  have l₀ : l < L.1 := (Perch.in_stack.mp z).1
  rcases lt_trichotomy k l with f|f|f
  · exact ((e.strict k l f l₀).ne h).elim
  · exact f
  exact ((e.strict l k f k₀).ne h.symm).elim

local notation "path₀" => path n N H a κ D p₀ b₀ m₀

theorem trace_ok (r : Raw n χ κ D p₀) (e : ∀ i : Fin n, m₀ i.val = true ↔ μ i)
    (j : ℕ) (z : j < d) :
    column n (trace n N H a d κ D p₀ b₀ m₀ X) j =
      chain (Reel.step n κ) (pick₀) κ.1 *ᵥ column n X j := by
  have f := (fresh (N:=N) (H:=H) (a:=a) (b₀:=b₀) r e).partition
  rw [trace,path,Slice.compressed,done (f.straight r) j z,f.compressed r]
  rfl

omit [NeZero n] in
theorem length (n N H a : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (b₀ m₀ : Mem Bool) :
    (path n N H a κ D p₀ b₀ m₀).1 ≤ D.1 := (Compact.built _ _).bound

end NR15.Root.Thin
