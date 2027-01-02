import NR53.WideLabLedgerArchive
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
  {r t ℓ : ℕ} {l : ℤ} {u : Ids} {flags : Mem Bool}
  {Y X : Type} {J : Type*} {T : J → ℝ}
variable {d : Patch F} {z : Palette} {y : Leaf F} {p₀ : Mem ℤ}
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

abbrev Paint := (ℕ × Mem Bool) × Mem Bool × Mem ℤ × Ids × Mem Ids

namespace Paint
variable (u : Paint)

def size := u.1.1
def rows := u.1.2
def mask := u.2.1
def key := u.2.2.2.1
def localAxes := u.2.2.2.2
def shade (i : ℕ) := if u.mask i then !(u.rows i) else u.rows i
def tone := tab false u.size u.shade
def fee (i : ℕ) := if u.mask i then 0 - u.2.2.1 i else u.2.2.1 i
def due := tab 0 u.size u.fee
def colors : Palette := (u.tone,enumerate u.tone u.size)
def pages (F : Type) [Field F] := tab (empty F) u.size (fun i => blank F (u.localAxes i) u.due)

def issue (F : Type) [Field F] : Log F := (identity u.size,u.colors,u.key,u.pages F)

end Paint

structure Colored (x : Paint) (B : Base V n) (r : ℕ) : Prop where
  size : x.size = n
  rows : ((range n).filter (fun i => x.rows i)).card ≤ r
  mask : ∀ i : Fin n, x.mask i.val = true ↔ ∃ g, B.axis g = i
  roots : Names x.key (fun g => (B.axis g).val)
  localAxes : ∀ g, Listed (x.localAxes (B.axis g).val) (B.area g)
  grades : ∀ g, ∀ i ∈ B.area g, x.2.2.1 i.val = B.price g i
  side : B.side = signs (fun i => x.rows i.val)

theorem paid_paint (a : J → Paint) (h : Budget T)
    (p : ∀ i, ((a i).size:ℝ) ≤ T i) :
    Paid F a (fun i => (a i).issue F) T := by
  let w := Fixed.var (F:=F) (X:=Paint)
  let t := Fixed.var (F:=F) (X:=Paint × ℕ)
  let n := w.fst.fst
  let mask := t.fst.snd.fst.get t.snd
  let raw := t.fst.snd.snd.fst.get t.snd
  let b := t.fst.fst.snd.get t.snd
  let cost := mask.branch ((Fixed.int 0).minus raw) raw
  let j := Fixed.var (F:=F) (X:=(Paint × Mem ℤ) × ℕ)
  have hn := n.paid a h
  have v := n.payTab (.num 0) t.snd a h p
  have x := n.payTab (.bit false) (mask.branch b.neg b) a h p
  have y := n.payTab (.int 0) cost a h p
  let α := Fixed.var (F:=F) (X:=(ℕ × Mem Bool) × ℕ)
  have l := (hn.pair x).seq (Fixed.left.enumerate (α.fst.snd.get α.snd) _ h p)
  have z := (Paid.input.pair y).seq (Fixed.left.fst.fst.payTab fixed_empty
    (fixed_blank (j.fst.fst.snd.snd.snd.snd.get j.snd) j.fst.snd) _ h p)
  exact (hn.pair (v.pair v)).pair
    ((x.pair l).pair (Paid.input.snd.snd.snd.fst.pair z))
section
variable {x : Paint}
namespace Colored
variable (h : Colored x B r)

section

include h

theorem on_leaf (u : i ∈ B.area g) :
    x.mask i.val = true ↔ i = B.axis g := by
  rw [h.mask]
  refine ⟨?_,fun e => ⟨g,e.symm⟩⟩
  rintro ⟨j,rfl⟩
  rw [B.eq (B.mem j) u]

theorem price (u : i ∈ B.area g) :
    x.due i.val = switch (B.axis g) (B.price g) i := by
  simp only [Paint.due,tab_in _ _ (i.isLt.trans_eq h.size.symm),Paint.fee,
    h.on_leaf u,h.grades g i u,switch,zero_sub]

theorem color (u : i ∈ B.area g) :
    switch (B.axis g) B.side i = if x.tone i.val then 1 else -1 := by
  simp only [Paint.tone,tab_in _ _ (i.isLt.trans_eq h.size.symm),Paint.shade,
    h.on_leaf u,h.side,switch,signs]
  by_cases e : i = B.axis g
  · have f (x : Bool) : -(if x then (1:ℤ) else -1) = if (!x) then (1:ℤ) else -1 := by
      cases x <;> decide
    simp only [e,if_true,f]
  simp only [e,if_false]

theorem colored (g : V) : Tones x.colors (B.area g) (switch (B.axis g) B.side) :=
  ⟨fun _ d => h.color d,fun i _ v =>
    (enumerate_spec x.tone x.size).all _ (i.isLt.trans_eq h.size.symm) v⟩

end

/-! Only entry rows and entry pivots can occur in the common row list. Start the log with no historical columns. -/
section

include h

theorem count : x.colors.2.1 ≤ r + Fintype.card V := by
  let u := enumerate x.tone x.size
  let s := univ.image (fun g => (B.axis g).val)
  have g : Lists x.tone x.size u := enumerate_spec _ _
  have sub : (range u.1).image u.2 ⊆ (range n).filter (fun i => x.rows i) ∪ s := by
    intro i w
    obtain ⟨j,z,rfl⟩ := mem_image.mp w
    obtain ⟨bound,y⟩ := g.valid _ (mem_range.mp z)
    let t : Fin n := ⟨u.2 j,bound.trans_eq h.size⟩
    rw [Paint.tone,tab_in _ _ bound,Paint.shade] at y
    by_cases b : x.rows (u.2 j) = true
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (bound.trans_eq h.size),b⟩)
    have e : x.mask (u.2 j) = true := by
      by_contra a
      simp [b,a] at y
    obtain ⟨i,t'⟩ := (h.mask t).mp e
    exact mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,congrArg Fin.val t'⟩)
  have w := card_le_card sub
  rw [card_image_of_injOn (show Set.InjOn u.2 ↑(range u.1) from
    fun i a j b c => g.inject _ (mem_range.mp a) _ (mem_range.mp b) c),card_range] at w
  have y : s.card ≤ Fintype.card V := card_image_le.trans_eq card_univ
  exact w.trans ((card_union_le _ _).trans (Nat.add_le_add h.rows y))

theorem stored (F : Type) [Field F] :
    Stored (x.issue F) (Function.Embedding.refl (Fin n)) B (starter F B)
      (r + Fintype.card V) := by
  have eq (g : V) : (x.issue F).leaf (B.axis g).val =
      blank F (x.localAxes (B.axis g).val) x.due :=
    tab_in (empty F) (fun i => blank F (x.localAxes i) x.due) ((B.axis g).isLt.trans_eq h.size.symm)
  refine ⟨?_,h.roots,h.colored,?_,?_,h.count⟩
  · change Carries (identity x.size) _
    rw [h.size]
    exact carries_id n
  · intro g
    rw [eq]
    exact start F _ (h.localAxes g) _ (fun _ e => h.price e)
  intro g
  rw [eq]
  exact Nat.zero_le _

end

end Colored
end


end Ledger
end NR53.Wedge.Spin.Deferred
