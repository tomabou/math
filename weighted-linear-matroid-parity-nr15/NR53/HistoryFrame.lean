import NR53.HistoryClosed

/-! When a class continues, its unique large child accounts for every marked row. All other current children have direct records. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Packing
open Finset Recovery Recovery.Book Wedge Wedge.Recover
open scoped Classical
open Sample
variable {n p : ℕ} {M : Finset (Fin n)} {E : Finset (Sample (Fin n))}
variable {F : Type} [Field F] [DecidableEq F] {q : Model M E} {c : Key M E}
  {pin : Fin n} {T P : Tagged F (Fin n) (Fin p)} {X L : Set (Fin n)}
  {π ρ τ : Fin n → ℤ} {B D₀ : Recovery.Book F} {W V : Set ℕ} {s : ℕ}
open Skew Skew.Hubs
variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {S : Set H} {γ : Fin n → Bool} {k j : H} {i : Fin n}
  {Q : H → Tagged F (Fin n) (Fin p)} {a : H → Slot} {Y : H → Finset (Sample (Fin n))}
variable [Fintype H]

namespace Formed
variable (f : Formed q R S γ pin Q π τ Y a B W)

section

include f

structure Same (_f : Formed q R S γ pin Q π τ Y a B W) (j : H) : Prop where
  child : j ∈ S
  live : point R γ j ∈ Y j
  color_eq : color M (point R γ j) = color M (rangeOf R S γ pin)

variable {f} (r : f.Same j)
include r

theorem Same.record :
    Stored q f.idx (Q j) (R.hub j) π τ (point R γ j).1 (a j) B W := by
  have l := (f.valid j r.child).grown r.live
  have u : key M ((f.valid j r.child).inside.sub r.live) = f.idx := Subtype.ext r.color_eq
  rw [u] at l
  exact l

theorem Same.marked (v : R.ofAxis i ∈ S) (t : i ∈ M) : R.ofAxis i = j := by
  have a : i ∈ (rangeOf R S γ pin).1 ∩ M := mem_inter.mpr ⟨range_mem.mpr v,t⟩
  rw [← (Prod.mk.inj r.color_eq).1] at a
  exact point_mem.mp (mem_inter.mp a).1

theorem Same.ordinary (v : k ∈ S) (d : k ≠ j) : Y k = ∅ := by
  have e := (f.valid k v).past
  rcases e.last with t|t
  · exact t
  obtain ⟨i,a⟩ := e.live _ t
  have p := point_mem.mp (mem_inter.mp a).1
  exact (d (p.symm.trans (r.marked (i:=i) (by rw [p];exact v) (mem_inter.mp a).2))).elim

theorem Same.match_upper : Match R S γ (q.node f.idx true)
    (Grove.place (Key M E) ((univ.filter (fun i => R.ofAxis i = j)) ∪ M)) (R.hub j).val := by
  apply q.toEnds.grove.upper_match (x:=f.idx) q.main.picks f.mark
  · exact fun i l => (q.toEnds.finish _ (f.cell.sub (mem_insert_self _ _))).1 (range_mem.mpr l)
  obtain ⟨_,_,_,e,_⟩ := r.record.base
  exact fun i l => point_mem.mp (e.sub l)

theorem Same.main (b : modeKey M R γ S pin a s) : (R.hub j).val = s := by
  apply (b j r.child).mpr
  refine ⟨(f.valid j r.child).bit.mpr r.live,?_⟩
  rw [(Prod.mk.inj r.color_eq).1]
  have := card_pos.mpr f.pos
  omega

end

/-! Identify the base and the distinguished child at a first formation using the flags and row counts of the current slots. -/
section

include f

variable (d : f.start)
include d

theorem first : q.A f.idx = (rangeOf R S γ pin).1 := 
  congrArg Prod.fst (f.parts.opens q.toEnds f.cell f.up d)

theorem named (v : j ∈ S) (e : point R γ j ∈ Y j) :
    q.target f.idx = some (key M ((f.valid _ v).inside.sub e)) ↔
      ((rangeOf R S γ pin).1 ∩ M).card < ((point R γ j).1 ∩ M).card*2 :=
  f.parts.checked q.toEnds f.cell f.up d q.main v e

theorem heavy (b : modeKey M R γ S pin a s) (r : R.ofAxis i ∈ S) :
    (R.hub (R.ofAxis i)).val = s ↔ ∃ y, q.target f.idx = some y ∧ i ∈ q.B y := by
  rw [b _ r,(f.valid _ r).bit]
  constructor
  · rintro ⟨e,u⟩
    exact ⟨_,(f.named d r e).mpr u, ((f.closed d).layout _ r _ ((f.valid _ r).branch e) i).mpr rfl⟩
  rintro ⟨y,l,m⟩
  obtain ⟨j,v,e,rfl⟩ := f.parts.present q.toEnds f.cell f.up d q.main l
  have u := ((f.closed d).layout _ v _ ((f.valid _ v).branch e) i).mp m
  subst j
  exact ⟨e,(f.named d r e).mp l⟩

theorem match_base (b : modeKey M R γ S pin a s) :
    Match R S γ (q.node f.idx false) (Grove.place (Key M E) univ) s := by
  apply q.toEnds.grove.lower_match q.main.picks (R:=R) (S:=S) (x:=f.idx) f.mark _ (fun i => f.heavy (i:=i) d b)
  · intro j v e
    obtain ⟨l,_⟩ := (b j v).mp e
    obtain ⟨i,z⟩ := (f.valid j v).past.live _ ((f.valid j v).bit.mp l)
    exact ⟨i,point_mem.mp (mem_inter.mp z).1,(f.mark i).mpr (mem_inter.mp z).2⟩
  intro i v
  rw [f.first d]
  exact range_mem.mpr v

theorem links : FamilyLinks S (q.node f.idx false) (arrival q R γ Y) := by
  apply q.toEnds.grove.family (mode:=q.mode) (e:=some (f.idx,false)) q.main.picks (f.closed d).layout
  intro j v y t
  obtain ⟨e,rfl⟩ := (f.valid j v).found t
  exact .inr ⟨_,rfl,f.parts.subordinate q.toEnds f.cell f.up d v e⟩

end

end Formed

/-! Information present at a full formation: the old price on each axis, contact blocks, normalized row and concrete child pointers. -/
section
open Recovery.Pins
variable [Fintype U] {G : R.Resolution} {C : Mem Card} {g : Grid F} {w : Mem F} {l : Mem Pointer}
  {z : Fin n → F} {A : Form F (Fin n → F)} {idx off : ℕ}

structure Frame (G : R.Resolution) (k : H) (pin : Fin n) (γ : Fin n → Bool)
    (Q : H → Tagged F (Fin n) (Fin p)) (π τ : Fin n → ℤ) (C : Mem Card)
    (g : Grid F) (w : Mem F) : Prop where
  full : G.full k
  piv : G.row k pin = 1
  clean : R.NoInside D.B
  zero : ∀ j, G.together k j → Q j ∅ 0 0 1 1
  star : ∀ j, G.together k j → Realizes π τ (forget (Q j))
    (stars F (R.hub j) {i | R.ofAxis i = j})
  card : Archive R {j | G.together k j} π γ C
  side : ∀ i, τ i = sign (γ i)
  graded : Graded D.B γ Bool.not
  mark : ∀ i, G.row k i ≠ 0 → γ i = γ pin
  row : ∀ i : Fin n, G.together k (R.ofAxis i) → w i.val = G.row k i
  coeff : ∀ i j : Fin n, G.together k (R.ofAxis i) → G.together k (R.ofAxis j) →
    R.ofAxis i ≠ R.ofAxis j → γ i = true → γ j = false → (if π i + π j = 0 then g i.val j.val else 0) = D.B i j

theorem Frame.pack (t : Frame G k pin γ Q π τ C g w) 
    {Z : Region} {d : H → Option Z.H} {y : Fin n → Z.I}
    (h : FamilyLinks {j | G.together k j} Z d)
    (m : Match R {j | G.together k j} γ Z y s) : 
    Layer G k pin π τ Q Z d s C g w :=
  ⟨t.full,ne_of_eq_of_ne t.piv one_ne_zero,t.clean,t.zero,t.star,h,
    γ,y,t.card,m,t.side,t.graded,t.mark,t.row,t.coeff⟩

structure RowStep (G : R.Resolution) (k : H) (pin : Fin n) (γ : Fin n → Bool)
    (Q : H → Tagged F (Fin n) (Fin p)) (π ρ τ : Fin n → ℤ) (C : Mem Card)
    (g : Grid F) (w : Mem F) (A : Form F (Fin n → F)) (z : Fin n → F) : Prop 
    extends Frame G k pin γ Q π τ C g w where
  add : ∃ t, ∀ i : Fin n, G.together k (R.ofAxis i) → i ≠ pin → ρ i = π i + t
  next : Realizes ρ τ (forget (mount G k pin z A Q)) 
    (stars F pin {i | G.together k (R.ofAxis i)})

end

end NR53.Packing
