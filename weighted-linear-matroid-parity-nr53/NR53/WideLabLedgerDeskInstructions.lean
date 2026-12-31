import NR53.WideLabLedgerOrient
import NR53.WideLabTaskSlots
import NR53.WideLabTaskCatalogue

/-! The bidirectional address test makes exactly the surviving row labels visible. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
open scoped Classical
namespace Ledger
variable {F : Type} [Field F] [DecidableEq F]
  {n m : ℕ} {L S : Set (Fin n)} {p s : Fin n → ℤ} {a b i j : Fin n}
  {M : (Fin n → F) ≃ₗ[F] (Fin n → F)}
  {A Z : Form F (Fin n → F)} {G : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r t ℓ : ℕ} {l : ℤ} {u : Ids}
  {Y X : Type} {J : Type*} {T : J → ℝ}

section
variable {d : Patch F} {y : Leaf F} {p₀ : Mem ℤ}
open Branched
variable {α : Addresses} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m} {σ : Fin m → Bool}
variable {o : Order F} {v : Log F} {w : J → Order F}
variable {V : Type} [Fintype V] {g : V} {b₀ : ℕ}
variable {B : Base V n} {D : V → Act F n} {k : ℕ}
open Crop
variable {c : Upper (Fin m)} {β : Spin.Structure (Fin m)}
  {ρ φ ψ : Fin m → Fin m} {π χ τ χ₁ : Fin m → ℤ} {H : Form F (Fin m → F)}
  {c' : Upper (Fin t)} {ρ' : Fin t → Fin t} {π' χ' : Fin t → ℤ}
variable {D' : V → Act F n} {Z₀ W : List (Fin m)}
variable {i₀ j₀ a₀ b₀ : Fin m} {d₁ : Act F n} {d₂ : Act F m}
open Wedge.Recover
variable [DecidableEq V]
variable {p₁ : ℕ} {τ₀ : Fin n → Fin p₁ → Prop} {P : V → Tagged F (Fin n) (Fin p₁)}
  {π₀ : Fin n → ℤ} {γ : V → Spin.Structure (Fin n)}
  {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {Γ : V → Spin.Structure (Fin m)}
  {U₀ : V → Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {δ₀ : V → Act F m} {j₁ : V → Fin m}
local notation "Op" => Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)
variable {r₀ : Bool} {a₁ : Upper (Fin m)} {l₀ l₁ : List V} {I₀ I₁ : Set V}
  {Q Q' : FamilyOut F (Fin m)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
variable {a₂ : Spin.Structure (Fin m)} {S₀ S₁ : Finset V}
  {π₁ χ₂ p₂ s₂ : Fin m → ℤ}
variable {z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀}
open Branched.Rescan.Period Front Phys Phys.Bands.Level Packing Recovery
open NR53.Wedge.Spin.Deferred.Blocks
variable {x₀ : Window F} {X₀ : J → Window F}

namespace Visible
variable (h₀ : Visible x₀ e σ H)

section

include h₀

theorem live (j : Fin m) : x₀.visible (e j).val = true := by
  simp [Window.visible,h₀.carries.pos,h₀.carries.label,h₀.board.size,j.isLt]

theorem seen (h : x₀.visible i.val = true) : i ∈ Set.range e := by
  obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp h
  let j : Fin m := ⟨_,(of_decide_eq_true a).trans_eq h₀.board.size⟩
  exact ⟨j,Fin.ext ((h₀.carries.label j).symm.trans (of_decide_eq_true b))⟩

theorem dark (h : i ∉ Set.range e) : x₀.visible i.val = false :=
  Bool.eq_false_iff.mpr (fun u => h (h₀.seen u))

theorem flags_at (i : Fin n) : x₀.flags i.val = x₀.lit i.val :=
  tab_in false x₀.lit (i.isLt.trans_eq h₀.carries.size.symm)

theorem lit_at (i : Fin m) : x₀.lit (e i).val = σ i := by
  rw [Window.lit,h₀.live,h₀.carries.pos,h₀.board.color,Bool.true_and]

theorem read (h : x₀.flags i.val = true) (j : Fin n) :
    x₀.grid i.val j.val = x₀.atCell i.val j.val := by
  rw [h₀.flags_at] at h
  have used := (enumerate_spec x₀.lit x₀.1.1).all i.val
    (i.isLt.trans_eq h₀.carries.size.symm) h
  exact (congrFun (steps_at x₀.slots (fun _ => 0) x₀.stripe _ _ used) j.val).trans
    (tab_in 0 (x₀.atCell i.val) (j.isLt.trans_eq h₀.carries.size.symm))

end

/-! The row grid represents the old-width pullback and keeps the same two colors. -/
section

include h₀

theorem surviving (u : x₀.flags i.val = true) : i ∈ Set.range e := by
  rw [h₀.flags_at,Window.lit] at u
  exact h₀.seen (Bool.and_eq_true _ _ |>.mp u).1

theorem read_entry (h : x₀.flags i.val = true) (j : Fin n) :
    x₀.grid i.val j.val = (H.pull (Crop.take F e)).val (axis F i) (axis F j) := by
  rw [h₀.read h]
  obtain ⟨i,rfl⟩ := h₀.surviving h
  rw [h₀.flags_at,h₀.lit_at] at h
  change x₀.atCell _ _ = H.val (Crop.take F e _) (Crop.take F e _)
  rw [Window.atCell,h₀.carries.pos,take_axis]
  by_cases y : j ∈ Set.range e
  · obtain ⟨j,rfl⟩ := y
    rw [h₀.live,ite_eq_left rfl,h₀.carries.pos,take_axis]
    exact h₀.board.row _ _ h
  rw [take_out y,map_zero,h₀.dark y]
  rfl

theorem outside {c : Directory} (t : rowAt c = x₀.flags) :
    Outside c (H.pull (Crop.take F e)) x₀.grid := by
  refine ⟨?_,fun i j v _ => h₀.read_entry (t ▸ v) j⟩
  intro i j b
  rw [t,h₀.flags_at,h₀.flags_at] at b
  change H.val (Crop.take F e _) (Crop.take F e _) = 0
  by_cases q : i ∈ Set.range e
  case neg => rw [take_out q,map_zero,LinearMap.zero_apply]
  by_cases r : j ∈ Set.range e
  case neg => rw [take_out r,map_zero]
  obtain ⟨i,rfl⟩ := q
  obtain ⟨j,rfl⟩ := r
  rw [take_axis,take_axis]
  rw [h₀.lit_at,h₀.lit_at] at b
  by_contra u
  have v := h₀.board.graded i j u
  rw [b] at v
  cases q : σ j <;> simp [q] at v

end

end Visible

/-! The lifted table charges each live row exactly once. -/
def tally (σ : Fin m → Bool) := (univ.filter (fun i => σ i)).card

theorem Visible.height (h : Visible x₀ e σ H) : x₀.slots.1 = tally σ := by
  let a := enumerate_spec x₀.lit x₀.1.1
  let k : Fin x₀.slots.1 → Fin n := fun j => ⟨_,(a.valid _ j.isLt).1.trans_eq h.carries.size⟩
  have g (i : Fin x₀.slots.1) : k i ∈ Set.range e := by
    exact h.surviving ((h.flags_at _).trans (a.valid _ i.isLt).2)
  choose f p using g
  have inj : Function.Injective f := by
    intro i j y
    exact Fin.ext (a.inject _ i.isLt _ j.isLt (congrArg Fin.val (show k i = k j by rw [← p,← p,y])))
  have v : univ.image f = univ.filter (fun i => σ i) := by
    ext i
    simp only [mem_image,mem_univ,true_and,mem_filter]
    constructor
    · rintro ⟨j,rfl⟩
      rw [← h.lit_at,p]
      exact (a.valid _ j.isLt).2
    intro m
    obtain ⟨j,t,s⟩ := a.all _ ((e i).isLt.trans_eq h.carries.size.symm)
      ((h.lit_at i).trans m)
    exact ⟨⟨j,t⟩,e.injective ((p ⟨j,t⟩).trans (Fin.ext s))⟩
  rw [tally,← v,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

/-! Count live physical rows directly in the directory. -/
theorem window_rows {c : Directory} (h : c.1 = x₀.1.1) (f : rowAt c = x₀.flags) :
    (Blocks.rows c).card = x₀.slots.1 := by
  have v := enumerate_spec x₀.lit x₀.1.1
  have eq : Blocks.rows c = (range x₀.slots.1).image x₀.slots.2 := by
    ext i
    rw [Blocks.rows,h,f,mem_filter,mem_image]
    constructor
    · rintro ⟨m,g⟩
      have a := mem_range.mp m
      rw [Window.flags,tab_in _ _ a] at g
      obtain ⟨j,b,y⟩ := v.all i a g
      exact ⟨j,mem_range.mpr b,y⟩
    rintro ⟨j,a,rfl⟩
    obtain ⟨b,y⟩ := v.valid j (mem_range.mp a)
    exact ⟨mem_range.mpr b,(tab_in false x₀.lit b).trans y⟩
  rw [eq,card_image_of_injOn,card_range]
  exact fun i a j b c => v.inject _ (mem_range.mp a) _ (mem_range.mp b) c

theorem tally_first (m r : ℕ) : tally (rowBits m r) ≤ r := by
  let s := univ.filter (fun i => rowBits m r i)
  have a : s.image Fin.val ⊆ range r := by
    rintro _ v
    obtain ⟨i,b,rfl⟩ := mem_image.mp v
    exact mem_range.mpr (of_decide_eq_true (mem_filter.mp b).2)
  have z := card_le_card a
  rw [card_image_of_injective _ Fin.val_injective,card_range] at z
  exact z

/-! Write one old-width row for each live row and read missing coordinates as zero. -/
theorem fixed_visible {x : X → Window F} {i : X → ℕ}
    (v : Fixed F x) (g : Fixed F i) : Fixed F (fun k => (x k).visible (i k)) := by
  let m := v.fst.snd.snd.get g
  exact (m.lt v.snd.fst).both ((v.fst.snd.fst.get m).eq g)

theorem fixed_lit {x : X → Window F} {i : X → ℕ}
    (v : Fixed F x) (g : Fixed F i) : Fixed F (fun k => (x k).lit (i k)) :=
  (fixed_visible v g).both (v.snd.snd.fst.get (v.fst.snd.snd.get g))

theorem fixed_out {x : X → Window F} {i j : X → ℕ}
    (v : Fixed F x) (g : Fixed F i) (q : Fixed F j) :
    Fixed F (fun k => (x k).atCell (i k) (j k)) :=
  (fixed_visible v q).branch ((v.snd.snd.snd.get (v.fst.snd.snd.get g)).get
    (v.fst.snd.snd.get q)) (.lit 0)

theorem paid_flags (a : J → Window F) (h : Budget T)
    (q : ∀ i, ((a i).1.1:ℝ) ≤ T i) :
    Paid F a (fun i => (a i).flags) T :=
  Fixed.left.fst.payTab (.bit false) (fixed_lit Fixed.left Fixed.right) a h q

theorem paid_grid (a : J → Window F) (h : Budget T)
    (q : ∀ i, ((a i).1.1:ℝ) ≤ T i)
    (m : ∀ i, ((a i).slots.1:ℝ) * ((a i).1.1+1:ℝ) ≤ T i) :
    Paid F a (fun i => (a i).grid) T := by
  have s : Paid F a (fun i => (a i).slots) T :=
    Fixed.left.fst.enumerate (fixed_lit Fixed.left Fixed.right) a h q
  apply (Paid.input.pair s).seq
  let U := fun i => ((a i).1.1:ℝ)+1
  refine pay_uniform (w:=fun i => (a i,(a i).slots)) (U:=U)
    (v:=fun x i => x.1.stripe i) h Fixed.right (Fixed.lit 0).empty
    (fun _ => by simp [U]) m ?_
  let v := Fixed.var (F:=F) (X:=(Window F × Ids) × ℕ)
  let k := Fixed.var (F:=F) (X:=((Window F × Ids) × ℕ) × ℕ)
  exact v.fst.fst.fst.fst.payTab (.lit 0) (fixed_out k.fst.fst.fst k.fst.snd k.snd)
    _ (fun _ => by simp [U]) (fun _ => le_add_of_nonneg_right zero_le_one)

end

/-! Read each eligible coordinate and its original query pointer from the stored price and owner panels. -/
section
open Branched
variable {α : Addresses} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m} {σ : Fin m → Bool}
variable {o : Order F} {v : Log F} {w : J → Order F}
variable {V : Type} [Fintype V] {g : V} {b₀ : ℕ}
variable {B : Base V n} {D : V → Act F n} {k : ℕ}
open Crop
variable {c : Upper (Fin m)} {β : Spin.Structure (Fin m)}
  {ρ φ ψ : Fin m → Fin m} {π χ τ χ₁ : Fin m → ℤ} {H : Form F (Fin m → F)}
  {c' : Upper (Fin t)} {ρ' : Fin t → Fin t} {π' χ' : Fin t → ℤ}
variable {D' : V → Act F n} {Z₀ W : List (Fin m)}
variable {i₀ j₀ a₀ b₀ : Fin m} {d₁ : Act F n} {d₂ : Act F m}
open Wedge.Recover
variable [DecidableEq V]
variable {p₁ : ℕ} {τ₀ : Fin n → Fin p₁ → Prop} {P : V → Tagged F (Fin n) (Fin p₁)}
  {π₀ : Fin n → ℤ} {γ : V → Spin.Structure (Fin n)}
  {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {Γ : V → Spin.Structure (Fin m)}
  {U₀ : V → Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {δ₀ : V → Act F m} {j₁ : V → Fin m}
local notation "Op" => Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)
variable {r₀ : Bool} {a₁ : Upper (Fin m)} {l₀ l₁ : List V} {I₀ I₁ : Set V}
  {Q Q' : FamilyOut F (Fin m)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
variable {a₂ : Spin.Structure (Fin m)} {S₀ S₁ : Finset V}
  {π₁ χ₂ p₂ s₂ : Fin m → ℤ}
variable {z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀}
open Branched.Rescan.Period Front Phys Phys.Bands.Level Packing Recovery
open NR53.Wedge.Spin.Deferred.Blocks
variable {x₀ : Window F} {X₀ : J → Window F}

section

abbrev ArchiveData (F : Type) := (ℕ × ℕ) × Mem (Pile F) × IndexStack F × Tables
abbrev Desk (F : Type) := (Log F × Mem ℕ × Flip.Board F) × ArchiveData F

def prior (r p : ℕ) (x : Cabinet F) (s : IndexStack F) (a : Tables) :
    ArchiveData F := ((r,p),x.2,s,a)

namespace Desk
variable (d : Desk F)

def log := d.1.1
def width := d.log.route.1
def screen : Window F := (d.log.route,d.1.2.2)
def index := d.2.2.2.2
def item (i : ℕ) := d.index.owners i
def marked (i : ℕ) := decide (d.item i < d.width) && d.index.virtualMask (d.item i)
def now (i : ℕ) := d.log.route.2.1 (d.1.2.1 (d.log.route.2.2 i))
def home (i : ℕ) := d.marked i && decide (d.now i = i)
def fee (i : ℕ) := (d.log.leaf (d.item i)).1.1.price
def bit (i : ℕ) := d.log.pigment.1 i
def admitted (i : ℕ) := d.marked i && decide (d.fee i i = d.fee i (d.now i)) &&
  !(d.bit i ^^ d.bit (d.now i))
def directory : Directory :=
  (d.width,tab false d.width d.home,tab 0 d.width d.now,tab false d.width d.admitted,d.screen.flags)

def room (j : ℕ) : Recovery.Labels.Name (Recovery.Book F) :=
  ((2*d.2.1.1+1,d.2.1.2),
   (d.2.2.2.1.2.1 j ((d.2.2.1 j).2.1-d.index.depths j)).head,d.2.2.2.1.2.2)

def visit (i : ℕ) : CutInput F :=
  (((d.log.leaf (d.item i)).1.1,d.item i),d.room (d.item i))

def task : Blocks.Task F :=
  ((d.directory,d.screen.grid),d.2.1.2,tab (d.visit 0) d.width d.visit)

end Desk

def pins (D : V → Act F n) (g : V) := (D g).pin
def fees (B : Base V n) (g : V) := switch (B.axis g) (B.price g)
def hues (B : Base V n) (g : V) := switch (B.axis g) B.side

end

/-! Each directory field, including the old grade comparison, is a fixed number of elementary instructions. -/
namespace Desk
variable {a : X → Desk F} {i : X → ℕ}

theorem fixed_width (w : Fixed F a) : Fixed F (fun y => (a y).width) :=
  w.fst.fst.fst.fst

theorem fixed_screen (w : Fixed F a) : Fixed F (fun y => (a y).screen) :=
  w.fst.fst.fst.pair w.fst.snd.snd

theorem fixed_item (w : Fixed F a) (k : Fixed F i) :
    Fixed F (fun y => (a y).item (i y)) :=
  w.snd.snd.snd.snd.snd.fst.get k

theorem fixed_marked (w : Fixed F a) (k : Fixed F i) :
    Fixed F (fun y => (a y).marked (i y)) := by
  let z := w.snd.snd.snd.snd
  let j := fixed_item w k
  exact (j.lt (fixed_width w)).both (z.snd.snd.snd.snd.snd.snd.snd.fst.get j)

theorem fixed_now (w : Fixed F a) (k : Fixed F i) :
    Fixed F (fun y => (a y).now (i y)) := by
  let r := w.fst.fst.fst.snd
  exact r.fst.get (w.fst.snd.fst.get (r.snd.get k))

theorem fixed_home (w : Fixed F a) (k : Fixed F i) :
    Fixed F (fun y => (a y).home (i y)) :=
  (fixed_marked w k).both ((fixed_now w k).eq k)

theorem fixed_admitted (w : Fixed F a) (k : Fixed F i) :
    Fixed F (fun y => (a y).admitted (i y)) := by
  let p := (w.fst.fst.snd.snd.snd.get (fixed_item w k)).fst.fst.fst.snd
  let b := w.fst.fst.snd.fst.fst
  let j := fixed_now w k
  exact ((fixed_marked w k).both ((p.get k).sameInt (p.get j))).both
    ((b.get k).xor (b.get j)).neg

theorem fixed_room (w : Fixed F a) (k : Fixed F i) :
    Fixed F (fun y => (a y).room (i y)) := by
  let x := w.snd
  let dep := (x.snd.fst.get k).snd.fst.dec (x.snd.snd.snd.fst.get k)
  exact ((((Fixed.num 2).times x.fst.fst).inc (.num 1)).pair x.fst.snd).pair
    (((x.snd.snd.fst.snd.fst.get k).get dep).fst.snd.pair x.snd.snd.fst.snd.snd)

theorem fixed_visit (w : Fixed F a) (k : Fixed F i) :
    Fixed F (fun y => (a y).visit (i y)) := by
  let j := fixed_item w k
  exact ((w.fst.fst.snd.snd.snd.get j).fst.fst.pair j).pair (fixed_room w j)

end Desk

end

end Ledger

end NR53.Wedge.Spin.Deferred
