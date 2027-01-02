import NR53.WideLabSurveyLocal
import NR53.ReplayTurn
import NR53.RestitchMarks

/-! A vanishing child coefficient forces a change from row to column. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Refill
open Matrix Finset Skew Wedge Front Phys
variable {F : Type} [Field F] [DecidableEq F] {n d o m a b : ℕ}
variable {x : File F} {r : Bool} {i j k : Fin n} {L J : Set (Fin n)}
  {p s π q t u : Fin n → ℤ} {l : ℤ} {v : Fin n → F}
  {root f g : Fin n → Fin n} {r₀ : Mem ℕ} {h h' : Fin n → Pile F}
  {C : Matrix (Fin n) (Fin n) F} {A H : Form F (Fin n → F)}
  {P₀ P₁ Q₀ Q₁ : FamilyOut F (Fin n)}
  {A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
local notation "V" => Fin n → F
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {G T R : Fin n → FamilyOut F (Fin n)}
open Reader
open Packing Restitch
open scoped Classical
open Skew.Hubs Wedge.Replay
variable {ν : Fin n → Fin n}

namespace Tops
open Restitch.Station
variable (e : Tops x C root π q o α B P₀ f G) (z : Exterior α.zone ν)
local notation "E" => Heads α ν f
local notation "Y" => active α ν f
local notation "U" => e.hubs z j v A
local notation "M" => small n x.rows
local notation "σ" => tones n x.rows
local notation "Y₀" => family α ν f q j v A

include e z

theorem turn (g : Localized U Y j)
    (clean : (U).NoInside (Y₀).B)
    (allow : Allowed q σ j v) (legal : Wedge.Legal q σ A)
    (h : k ∈ centers f α.zone)
    (wide : IndexStack.wide k (Reader.part f k))
    (outside : ∀ i ∈ α.zone, rowBits n x.rows i = true → f i = k)
    (zero : Spin.atPrice q j v k = 0) :
    rowBits n x.rows k = true ∧ rowBits n x.rows j = false := by
  let b : E := ⟨k,(on h.1).trans h.2⟩
  have m : b ∈ Y := h.1
  have a : (U).Broad b := IndexStack.wide_eq.mp (by rw [e.part_eq z b m]; exact wide)
  have r : Graded (Y₀).B (rowBits n x.rows) Bool.not := by
    rw [← paint_eq]
    exact color legal
  have t : ∀ i, (Y₀).c i ≠ 0 → rowBits n x.rows i = rowBits n x.rows j := by
    rw [← paint_eq]
    exact tint allow
  obtain ⟨p,i,_,u,w⟩ := g.plane.turn (row:=fun i => rowBits n x.rows i = true)
    m a clean zero (fun i y e₁ e₂ => e₁ (Subtype.ext <|
      (on ((e.mem z (j:=j) (v:=v) (A:=A) i).mp y)).trans
        (outside i ((e.mem z (j:=j) (v:=v) (A:=A) i).mp y) e₂)))
    (fun i l p w => by simp [r _ _ p,Bool.eq_false_iff.mpr w])
  exact ⟨p,(t i w).symm.trans (Bool.eq_false_iff.mpr u)⟩

end Tops

/-! Last visible frame and its entire interval of constant ownership. -/
namespace TraceRun

def layer (x : Refill.File F) (n o : ℕ) : Set (Fin n) := {i | Selected x n o i}

structure Seen (x : Refill.File F) (n : ℕ) (i : Fin n) (o m : ℕ) : Prop where
  early : m < o
  used : Selected x n m i
  final : ∀ r, m+1 ≤ r → r < o → ¬ Selected x n r i

theorem history (x : Refill.File F) (i : Fin n) (o : ℕ) :
    (Restitch.extent x n i o = 2 ∧ ¬ favored x n i o) ∨ ∃ m, Seen x n i o m := by
  induction o with
  | zero => exact .inl ⟨rfl,id⟩
  | succ o ih =>
    by_cases h : Selected x n o i
    · exact .inr ⟨o,Nat.lt_succ_self _,h,fun r t y => (Nat.not_le_of_gt y t).elim⟩
    rcases ih with ⟨u,v⟩|⟨m,r⟩
    · left; rw [Restitch.extent,favored,ite_eq_right h,ite_eq_right h]; exact ⟨u,v⟩
    refine .inr ⟨m,Nat.lt_succ_of_lt r.early,r.used,?_⟩
    intro k t w
    rcases (Nat.le_of_lt_succ w).eq_or_lt with rfl|b
    · exact h
    exact r.final _ t b

theorem Seen.price (h : Seen x n i o m) : Restitch.extent x n i o = (layer x n m).ncard := by
  rw [extent_away h.early h.final,Restitch.extent,ite_eq_left h.used]
  rfl

theorem Seen.broad (h : Seen x n i o m) (u : favored x n i o) :
    (x.flags m).1 = i.val ∧ IndexStack.wide i (layer x n m) := by
  rw [unchanged h.early h.final,favored,ite_eq_left h.used] at u
  exact u

theorem head (h : i ∈ layer x n o) : (x.cell i.val (o+1)).1 = (x.flags o).1 := by
  have a : (x.flags o).2.2.2.2 i.val = true := h
  change (x.write _ _ _).1 = _
  simp only [File.write,a,ite_true]

theorem Seen.head (h : Seen x n i o m)
    (s : (tag x n).Span 0 a L) (e : o ≤ a) (t : j ∈ layer x n m) :
    (x.cell j.val o).1 = (x.flags m).1 := by
  have u (k) (v : m+1 ≤ k) (w : k < o) : ¬ Selected x n k j := by
    intro m₀
    have d := s.nested _ _ (Nat.zero_le m) (Nat.le_of_lt v) (w.trans_le e)
    exact h.final k v w ((d.resolve_right (fun f => f _ t m₀)) i h.used)
  rw [untouched h.early u]
  exact TraceRun.head t

/-! An immediately preceding broad child owns all the row axes of this step. -/
section

structure Stage (x : Refill.File F) (n o : ℕ) (L : Set (Fin n)) (k : Fin n) : Prop where
  valid : o+1 < x.count
  current : (tag x n).Span 0 x.count Set.univ
  area : ∀ i, Selected x n (o+1) i ↔ i ∈ L
  pivot : (x.flags o).1 = k.val
  member : k ∈ layer x n o
  wide : IndexStack.wide k (layer x n o)
  below : layer x n o ⊆ L
  rows : ∀ i ∈ L, rowBits n x.rows i = true → i ∈ layer x n o

variable (a₀ : Stage x n o α.zone k) (e : Tops x C root π q (o+1) α B P₀ f G)
include a₀ e

theorem Stage.pin (y : i ∈ layer x n o) : f i = k :=
  Fin.ext ((e.live (a₀.below y)).head.symm.trans ((head y).trans a₀.pivot))

theorem Stage.mask (u : i ∈ α.zone) (h : Seen x n i (o+1) m) :
    layer x n m ⊆ part f (f i) ∧ (x.flags m).1 = (f i).val := by
  have v := (h.head a₀.current a₀.valid.le h.used).symm.trans (e.live u).head
  refine ⟨fun j w => ?_,v⟩
  have l := a₀.current.nested _ _ (Nat.zero_le m) h.early.le a₀.valid
  have b := (a₀.area j).mp ((l.resolve_right (fun r => r _ h.used ((a₀.area i).mpr u))) j w)
  exact Fin.ext ((e.live b).head.symm.trans ((h.head a₀.current a₀.valid.le w).trans v))

theorem Stage.small (u : i ∈ α.zone) (h : f i ≠ k) :
    (part f (f i)).ncard ≤ 2 := by
  apply not_lt.mp
  rw [Set.two_lt_ncard_iff]
  rintro ⟨a,b,c,r,s,t,m,n,p⟩
  have v := e.split.inside i u
  obtain ⟨j,l,d⟩ := (e.part _ v).thin.small fun y w =>
    Bool.eq_false_iff.mpr (fun q => h ((show f y = f i from w).symm.trans
      (a₀.pin e (a₀.rows _ (e.split.closed v w) q))))
  rcases d _ r with rfl|rfl <;> rcases d _ s with rfl|rfl <;>
    rcases d _ t with rfl|rfl <;> contradiction

end

/-! The unique broad predecessor dominates the physical priority comparison. -/
section
variable (a₀ : Stage x n o α.zone k) (e : Tops x C root π q (o+1) α B P₀ f G)

section

include a₀ e

theorem Stage.size (u : i ∈ α.zone) :
    Restitch.extent x n i (o+1) ≤ Restitch.extent x n k (o+1) := by
  have y : Restitch.extent x n k (o+1) = (layer x n o).ncard := by
    rw [Restitch.extent,ite_eq_left (show Selected x n o k from a₀.member)]; rfl
  have w := ((width_wide a₀.member).mp a₀.wide).le
  rw [y]
  rcases history x i (o+1) with h|⟨m,h⟩
  · exact h.1.trans_le w
  obtain ⟨d,c⟩ := a₀.mask e u h
  rw [h.price]
  by_cases r : f i = k
  · rw [r] at c
    obtain ⟨j,t,p⟩ := a₀.current.active _ (Nat.zero_le m) (h.early.trans a₀.valid)
    have v : j = k := Fin.ext (t.symm.trans c)
    subst j
    have q := a₀.current.nested _ _ (Nat.zero_le m) (Nat.le_of_lt_succ h.early)
      (Nat.lt_of_succ_lt a₀.valid)
    exact Set.ncard_le_ncard (q.resolve_right (fun s => s _ p a₀.member))
  exact (Set.ncard_le_ncard d).trans ((a₀.small e u r).trans w)

theorem Stage.only (u : i ∈ α.zone) (v : favored x n i (o+1)) : i = k := by
  rcases history x i (o+1) with h|⟨m,h⟩
  · exact (h.2 v).elim
  obtain ⟨d,c⟩ := a₀.mask e u h
  obtain ⟨p,w⟩ := h.broad v
  have y : i = f i := Fin.ext (p.symm.trans c)
  apply y.trans
  by_contra r
  exact Nat.not_lt_of_ge ((Set.ncard_le_ncard d).trans (a₀.small e u r))
    ((width_wide (show i ∈ layer x n m from h.used)).mp w)

end

/-! An immediate parent in the same marked run reuses the child or changes side. -/
section

include a₀ e

theorem Stage.pick (priority : Priority x n)
    (w : (tag x n).Known (o+1) α.zone t q s l j v A₀) (u : j ∈ α.zone)
    (r : Spin.atPrice q j v k ≠ 0) : j = k := by
  have b : k ∈ α.zone := a₀.below a₀.member
  have h : q j = q k ∧ v k ≠ 0 := by simpa [Spin.atPrice] using r
  apply a₀.only e u
  refine priority _ w.valid j w.pin k ((w.area _).mpr b) ?_ ?_ ?_ (a₀.size e u)
  · rw [favored,ite_eq_left (show Selected x n o k from a₀.member)]
    exact ⟨a₀.pivot,a₀.wide⟩
  · rw [(e.live b).price,(e.live u).price,h.1]
  have y : x.vectors (o+1) k.val = v k :=
    (rectangle_in x.vectors w.valid k.isLt).symm.trans (congrFun w.row k)
  rw [y]; exact h.2

theorem Stage.linked (priority : Priority x n)
    (partners : Partners α.zone)
    (w : (tag x n).Known (o+1) α.zone t q s l j v A₀)
    (pos : 0 < l) (held : j ∈ α.zone) (h : v j = 1)
    (allow : Allowed q (tones n x.rows) j v) (legal : Wedge.Legal q (tones n x.rows) A)
    (off : ∀ i ∉ α.zone, A.val (axis F i) = 0)
    (cross : ∀ i k, α.together i k → A.val (axis F i) (axis F k) = 0)
    (sm : ∀ i ∉ α.zone, v i = 0)
    (real : Realizes (stretch q j l) (tones n x.rows) (Spin.installed P₀ q A j v) (stars F j α.zone)) :
    Bands.linked (rowBits n x.rows) k j := by
  by_cases r : Spin.atPrice q j v k = 0
  · obtain ⟨ν,z⟩ := partners.exterior
    have g := e.localized z pos held h allow legal off sm real
    have c : k ∈ centers f α.zone := ⟨a₀.below a₀.member,a₀.pin e a₀.member⟩
    have m : layer x n o ⊆ part f k := fun _ y => a₀.pin e y
    refine .inr (e.turn z g (e.clean z off cross) allow legal c
      (Bands.lift_wide a₀.wide a₀.member m k) ?_ r)
    exact fun i y t => a₀.pin e (a₀.rows i y t)
  exact .inl (a₀.pick e priority w held r).symm

end

end

end TraceRun

/-! The precise immediate predecessor condition passed to run compression. -/
section
open Spin Spin.Deferred
namespace TraceRun
variable {ρ : Fin n → Fin n} {c c₁ c₂ : Upper (Fin n)}

def LinkAt (x : Refill.File F) (n m : ℕ) :=
  ∀ o, m = o+1 → ∀ L (i j : Fin n), Stage x n o L i → (x.flags m).1 = j.val →
    Bands.linked (rowBits n x.rows) i j

theorem links {h : v j = 1} (e : Tops x C root π p o α A₀ P₀ f G)
    (pos : 0 < l) (held : j ∈ α.zone) (allow : Allowed p s j v)
    (legal : Wedge.Legal p s A) (off : ∀ i ∉ α.zone, A.val (axis F i) = 0)
    (cross : ∀ i k, α.together i k → A.val (axis F i) (axis F k) = 0)
    (sm : ∀ i ∉ α.zone, v i = 0)
    (loc : Located (installed P₀ p A j v) α.zone)
    (real : Realizes (stretch p j l) s (installed P₀ p A j v) (stars F j α.zone))
    (entry : (tag x n).Known o α.zone π p s l j v (A₀.trans (liftAt A j v h)))
    (paint : ∀ i ∈ α.zone, s i = tones n x.rows i)
    (prio : Priority x n) (pair : Partners α.zone) : LinkAt x n o := by
  rintro u rfl L k j' y z
  have t : L = α.zone := Set.ext fun i => (y.area i).symm.trans (entry.area i)
  have w : j' = j := Fin.ext (z.symm.trans entry.pin)
  subst L j'
  exact y.linked e prio pair entry pos held h (Restitch.Station.lights held allow sm paint)
    (correct_side legal off paint) off cross sm (with_tones paint loc real)

/-! Real components in the visible postorder satisfy predecessor priority. -/
theorem local_links (q : Orders x r o α π p s P₀ A₀)
    (label : ∀ k, x.root k.val = (root k).val)
    (a : α.Pairs (localName root))
    (even : α.EvenFees π) (base : ∀ i ∈ α.zone, π i = x.table.2 i.val)
    (paint : ∀ i ∈ α.zone, s i = tones n x.rows i)
    (clean : (tag x n).Fresh o α.zone) (fits : FitsInside α A₀ C)
    (prio : Priority x n) (pair : Partners α.zone)
    (low : o ≤ m) (high : m < o+α.nodes) : LinkAt x n m := by
  induction q with
  | void | pair => simp [Structure.nodes] at high;omega
  | @merge idx α β _ _ _ _ _ _ _ c d w h k =>
    have g := c.kept.taped.built
    have u := d.kept.taped.built
    obtain ⟨l,t⟩ := fits.join g.confined u.confined w
    rw [Structure.nodes,← Nat.add_assoc] at high
    change Partners (α.zone ∪ β.zone) at pair
    by_cases b : m < idx+α.nodes
    · exact h a.1 even.1 (fun _ y => base _ (.inl y)) (fun _ y => paint _ (.inl y))
        (clean.sub Set.subset_union_left) l (pair.shift w (fun _ e => u.other e)) low b
    rw [Set.union_comm] at pair
    exact k a.2 even.2 (fun _ y => base _ (.inr y)) (fun _ y => paint _ (.inr y))
      (clean.next w c.kept.taped.span) t (pair.shift w.symm (fun _ e => g.other e))
      (not_lt.mp b) high
  | @raise idx α _ _ _ _ _ _ _ _ ht _ c pos held allow legal off cross small range all entry data ih =>
    have d := c.kept.taped.built
    have fit := fits.down d cross
    rw [Structure.nodes,← Nat.add_assoc] at high
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ high) with b|rfl
    · exact ih a even base paint clean fit pair low b
    obtain ⟨f,G,v⟩ := local_placed c label a even base paint clean fit
    have r₀ := Built.raise (h:=ht) d pos held allow legal off small range all
    exact links v pos held allow legal off cross small r₀.good.located (all _ pos) entry paint prio pair
  | adjust _ _ y v =>
    exact v a (even.congr (fun _ q => (y _ q).1.symm))
      (fun _ q => (y _ q).1.trans (base _ q)) (fun _ q => (y _ q).2.2.trans (paint _ q))
      clean fits pair low high

/-! Every exposed intermediate slot satisfies predecessor priority. -/
theorem upper_links (q : Upper.Routed (tag x n) (StoredAt n x.rows x.blocks) r o c ρ π p s P₀ A₀)
    (label : ∀ k, x.root k.val = (root k).val)
    (a : Labels root ρ c)
    (even : c.FitsLeaves π s) (base : ∀ i ∈ c.full.zone, π i = x.table.2 i.val)
    (paint : ∀ i ∈ c.full.zone, s i = tones n x.rows i)
    (clean : (tag x n).Fresh o c.full.zone) (fits : FitsInside c.full A₀ C)
    (prio : Priority x n) (pair : Partners c.full.zone)
    (low : o ≤ m) (high : m < o+c.nodes) : LinkAt x n m := by
  induction q with
  | real h => exact local_links h label a even base paint clean fits prio pair low high
  | cut => rw [Upper.nodes] at high; omega
  | @merge idx α β _ _ _ _ _ _ _ _ c d w h k =>
    have g := c.kept.taped.built
    have u := d.kept.taped.built
    obtain ⟨l,t⟩ := fits.join g.confined u.confined w
    rw [Upper.nodes,← Nat.add_assoc] at high
    change Partners (α.zone ∪ β.zone) at pair
    by_cases b : m < idx+α.nodes
    · exact h a.1 even.1 (fun _ y => base _ (.inl y)) (fun _ y => paint _ (.inl y))
        (clean.sub Set.subset_union_left) l (pair.shift w (fun _ e => u.other even.2 e)) low b
    rw [Set.union_comm] at pair
    exact k a.2 even.2 (fun _ y => base _ (.inr y)) (fun _ y => paint _ (.inr y))
      (clean.next w c.kept.taped.span) t (pair.shift w.symm (fun _ e => g.other even.1 e))
      (not_lt.mp b) high
  | @raise idx α _ _ _ _ _ _ _ _ _ ht _ c pos held allow legal off cross small range all entry data ih =>
    have d := c.kept.taped.built
    have fit := d.down fits cross
    rw [Upper.nodes,← Nat.add_assoc] at high
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ high) with b|rfl
    · exact ih a even base paint clean fit pair low b
    obtain ⟨f,G,v⟩ := upper_placed c label a even base paint clean fit
    have r₀ := Upper.Build.raise (h:=ht) d pos held allow legal off small range all
    exact links v pos held allow legal off cross small r₀.good.located (all _ pos) entry paint prio pair
  | adjust _ _ y v =>
    exact v (a.congr (fun _ q => (y _ q).2.2.2.symm)) (even.congr (fun _ q => ⟨(y _ q).1.symm,(y _ q).2.2.1.symm⟩))
      (fun _ q => (y _ q).1.trans (base _ q)) (fun _ q => (y _ q).2.2.1.trans (paint _ q))
      clean fits pair low high

end TraceRun
end

end NR53.Branched.Refill
