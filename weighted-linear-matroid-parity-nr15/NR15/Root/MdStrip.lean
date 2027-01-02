import NR15.Root.MdWeights
import NR15.Root.MdFilter
import NR53.ArchiveCost
import NR53.PageBound
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open scoped symmDiff
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {l : ℤ} {j₀ i₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ : V → Upper (Fin n)} {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F


variable {κ : Archive F (Fin n)} {o : ℕ}


open scoped Classical
variable {slot : V → ℕ} {time : V → ℤ}



variable {cards : V → Ticket F n} {a₀ : Ticket F n}
variable {O : V → FamilyOut F (Fin n)}


variable {μ : Archive F (Fin n)} {f : ℕ → ℕ} {i : ℕ}



namespace Cut
namespace Lens

variable {z : Lens F} {I : Finset ℕ} {j t : ℕ} {r : Size} {a b : Fin n}
local notation "κ₀" => (orderTag n (tape z))

structure Organized (n : ℕ) (z : Lens F) : Prop where
  width : z.width = n
  positive : ∀ k < z.depth, 0 < z.length k
  order : (orderTag n z.tape).Span 0 z.depth Set.univ
  black : ∀ k < z.depth, ∃ a : Fin n, z.zone k a.val = true ∧ z.bits a.val = true

theorem Ready.organized (e : Ready z r c d I θ π τ Q A₀)
    (p : ∀ k < z.depth, ∃ a : Fin n, z.zone k a.val = true ∧ z.bits a.val = true) :
    Organized n z := by
  have w := e.tape.taped.span
  rw [zero_add,← e.depth] at w
  exact ⟨e.width,fun _ => e.positive,⟨fun _ _ _ _ _ => trivial,w.active,w.nested⟩,p⟩

variable (z : Lens F)
def rail (b : ℕ) := enumerate (fun k => z.zone k b) z.depth
def low (u : Ids) (i : ℕ) :=
  Front.Archive.cut u.1 (fun k => z.zone (u.2 k) i)
def start (u : Ids) (i : ℕ) :=
  if z.low u i < u.1 then u.2 (z.low u i) else z.depth

def cum (b t : ℕ) : Mem ℤ :=
  scan (fun _ => 0) (fun j a =>
    store a (j+1) (a j + if z.zone j b then z.length j else 0)) t

def line (b : ℕ) := (z.rail b,z.cum b z.depth)
def cost (u : Ids × Mem ℤ) (i t : ℕ) :=
  u.2 t - u.2 (min t (z.start u.1 i))
def shared (b i t : ℕ) :=
  ∑ k ∈ range t, if z.zone k b && z.zone k i then z.length k else 0

theorem cum_ok (b : ℕ) {i j : ℕ} (p : i ≤ j) :
    z.cum b j i = z.loss b i := by
  induction j generalizing i with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero p
    simp [cum,scan,loss]
  | succ j ih =>
    change store (z.cum b j) (j+1) (z.cum b j j + if z.zone j b then z.length j else 0) i = _
    rcases p.eq_or_lt with p|p
    · subst i
      rw [store_same,ih le_rfl]
      simp [loss,sum_range_succ]
    rw [store_other _ _ p.ne]
    exact ih (Nat.le_of_lt_succ p)

variable {z}
namespace Organized
variable (e : Organized n z)
include e

theorem carries (m : i ≤ j) (t : j < z.depth)
    (u : z.zone i a.val = true) (v : z.zone j a.val = true)
    (p : z.zone i b.val = true) : z.zone j b.val = true := by
  rcases e.order.nested _ _ (Nat.zero_le _) m t with f|f
  · exact f b p
  exact (f a u v).elim

theorem divided (a b : Fin n) :
    Front.Archive.Split (z.rail b.val).1 (fun k => z.zone ((z.rail b.val).2 k) a.val)
        (z.low (z.rail b.val) a.val) := by
  apply Front.Archive.split_of_monotone
  intro i j m t h
  rcases m.eq_or_lt with m|m
  · exact m ▸ h
  have p := enumerate_spec (fun k => z.zone k b.val) z.depth
  have u := (p.valid _ (m.trans t)).2
  obtain ⟨s,v⟩ := p.valid _ t
  exact e.carries (Postorder.Split.Pages.enum_lt _ _ m t).le s (a:=b) u v h

theorem begins (u : i < z.depth) (m : z.zone i b.val = true) :
    z.start (z.rail b.val) a.val ≤ i ↔ z.zone i a.val = true := by
  obtain ⟨j,p,v⟩ := (enumerate_spec (fun k => z.zone k b.val) z.depth).all _ u m
  let g := z.rail b.val
  let k := z.low g a.val
  have f := e.divided a b
  change j < g.1 at p
  change g.2 j = i at v
  have w : z.start (z.rail b.val) a.val ≤ i ↔ k ≤ j := by
    rw [start]
    change (if k < g.1 then g.2 k else z.depth) ≤ i ↔ k ≤ j
    rcases le_or_gt k j with h|h
    · rw [if_pos (h.trans_lt p),← v]
      rcases h.eq_or_lt with h|h
      · simp [h]
      exact iff_of_true (Postorder.Split.Pages.enum_lt _ _ h p).le h.le
    apply iff_of_false _ (not_le_of_gt h)
    split
    · rename_i w
      rw [← v]
      exact not_le_of_gt (Postorder.Split.Pages.enum_lt _ _ h w)
    exact not_le_of_gt u
  rw [w,← v]
  exact ⟨fun h => f.after j h p,fun h => le_of_not_gt fun s => by
    have v := f.before j s; exact Bool.false_ne_true (v.symm.trans h)⟩

theorem common (a b : Fin n) (w : t ≤ z.depth) :
    z.shared b.val a.val t =
      z.loss b.val t - z.loss b.val (min t (z.start (z.rail b.val) a.val)) := by
  let s := z.start (z.rail b.val) a.val
  induction t with
  | zero => simp [loss,shared]
  | succ t ih =>
    have h := ih (Nat.le_of_succ_le w)
    rw [shared,sum_range_succ]
    change z.shared b.val a.val t + _ = _
    rw [h]
    rcases le_or_gt s t with m|m
    · rw [min_eq_right (show s ≤ t from m),min_eq_right (show s ≤ t+1 by omega)]
      have p : (z.zone t b.val && z.zone t a.val) = z.zone t b.val := by
        cases f : z.zone t b.val
        · rfl
        exact (e.begins w (b:=b) f).mp m
      rw [p]
      simp only [loss,sum_range_succ]
      ring
    rw [min_eq_left (show t ≤ s by omega),min_eq_left (show t+1 ≤ s by omega)]
    have p : (z.zone t b.val && z.zone t a.val) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨x,y⟩ := Bool.and_eq_true _ _ |>.mp h
      exact (not_le_of_gt m) ((e.begins w (b:=b) x).mpr y)
    simp [p]

theorem eval (a b : Fin n) (w : t ≤ z.depth) :
    z.cost (z.line b.val) a.val t = z.shared b.val a.val t := by
  rw [cost,line,e.common a b w]
  exact congrArg₂ (· - ·) (z.cum_ok _ w) (z.cum_ok _ ((min_le_left _ _).trans w))

theorem le_loss (a b : Fin n) (w : t ≤ z.depth) :
    z.cost (z.line b.val) a.val t ≤ z.loss a.val t := by
  rw [e.eval a b w]
  apply sum_le_sum
  intro k h
  have p := (e.positive k ((mem_range.mp h).trans_le w)).le
  cases z.zone k b.val <;> cases z.zone k a.val <;> simp [p]

theorem nonnegative (a : Fin n) (w : t ≤ z.depth) : 0 ≤ z.loss a.val t := by
  apply sum_nonneg
  intro k h
  split
  · exact (e.positive k ((mem_range.mp h).trans_le w)).le
  exact le_rfl

theorem witness (a : Fin n) (w : t ≤ z.depth) (v : z.loss a.val t ≠ 0) :
    ∃ j < z.rows.1, z.cost (z.line (z.rows.2 j)) a.val t = z.loss a.val t := by
  let p := (range t).filter (fun k => z.zone k a.val)
  have y : p.Nonempty := by
    by_contra h
    apply v
    apply sum_eq_zero
    intro k t
    exact if_neg fun m => h ⟨k,mem_filter.mpr ⟨t,m⟩⟩
  let i := p.min' y
  have m : i ∈ p := p.min'_mem _
  obtain ⟨q,l⟩ := mem_filter.mp m
  obtain ⟨b,u,r⟩ := e.black i ((mem_range.mp q).trans_le w)
  obtain ⟨j,s,f⟩ := (enumerate_spec z.bits z.width).all _ (b.isLt.trans_eq e.width.symm) r
  refine ⟨j,s,?_⟩
  change z.cost (z.line ((enumerate _ _).2 j)) _ _ = _
  rw [f,e.eval a b w]
  apply sum_congr rfl
  intro k h
  by_cases t : z.zone k a.val = true
  · have g : i ≤ k := p.min'_le k (mem_filter.mpr ⟨h,t⟩)
    have d := e.carries g ((mem_range.mp h).trans_le w) (a:=a) l t (b:=b) u
    simp [d]
  simp [t]

end Organized
end Lens
end Cut
end NR53.Wedge.Spin.Deferred.Nested
