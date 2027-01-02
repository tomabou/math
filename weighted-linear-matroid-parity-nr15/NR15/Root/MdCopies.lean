import NR15.Root.MdShelf
import NR53.WideLabPostGuide
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Masks.Script
open Finset Matrix Skew Postorder.Split Contacts.Remap.Runs
open Branched Branched.Restitch Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n m k b t j o p r q : ℕ} {X Y : Type} {ι : Type*} {T U : ι → ℝ}
  {f : Mem ℕ} {g : Mem Bool} {d : Table}
  {s : Script} {x y : Grid F}
  {α : Spin.Structure (Fin n)} {π τ χ : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)} {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {L : Set (Fin n)} {l : ℤ} {i a : Fin n} {v : Fin n → F} {r₀ : Bool}
  {e : Fin m ↪ Fin n} {h₀ : Refill.File F}
local notation "pt" => Postorder.Split.cut


variable {ρ : Fin n → Fin n} {c : Upper (Fin n)} {grades : ℕ → ℤ}

theorem upper_again (w : Upper.Kept (WrittenAt (s.session n x)) r₀ o c ρ π τ χ P₀ B) :
    Upper.Kept (s.tape n x).Known r₀ o c ρ π τ χ P₀ B := by
  induction w with
  | real r => exact .real (again r)
  | cut a b c d f => exact .cut a b c d f
  | merge _ _ d a b => exact .merge a b d
  | raise _ a b c d f g h i j k u => exact .raise u a b c d f g h i j (written k)
  | adjust _ a b c => exact .adjust c a b

theorem upper_turn (v : Correct s.1) (a : s.width = n)
    (r : Projected (s.session n x) χ [] h₀ e L)
    (p : Regular s χ grades) (h : k < s.cuts.1) (c : pt s.cuts k ≤ o) (b : o < tip s.cuts k)
    {i j : Fin n} (i₀ : χ i = grades o) (i₁ : χ j = grades (o+1))
    (f : Signal (s.session n x) o i) (g : Signal (s.session n x) (o+1) j) :
    i = j := by
  have eq : sideAt [] χ = χ := by funext i;simp [sideAt,onSide]
  have w := r.edge g.valid (p.many _ h _ c b) (mono v a h c b) (by
    rw [eq];exact p.rows _ h _ c b) f.selected g.selected
  rw [eq] at w
  rcases w with d|⟨d,t⟩
  · exact d
  have := p.stable _ h _ c b
  omega

/-! Every segment admits the pivot needed for a valid compressed execution. -/
theorem upper_steady (v : Correct s.1) (a : s.width = n)
    (r : Projected (s.session n x) χ [] h₀ e L)
    (p : Regular s χ grades)
    (b : Marks (s.session n x) grades 0 s.count L χ) : s.Chains n x := by
  intro k h
  have eq : pt s.cuts k + len s.cuts k = tip s.cuts k := Agenda.position v.blocks h
  have u : tip s.cuts k < s.count := v.blocks.room h
  obtain ⟨i,_,f,g⟩ := b (pt s.cuts k) (Nat.zero_le _) (by omega)
  refine ⟨i,fun j y => ?_,fun j y => mono v a h (Nat.le_add_right _ _)
    (by rw [← eq];exact Nat.add_lt_add_left y _)⟩
  suffices χ i = grades (pt s.cuts k+j) ∧
      Signal (s.session n x) (pt s.cuts k+j) i from this.2
  induction j with
  | zero => exact ⟨f,g⟩
  | succ j ih =>
    rw [← Nat.add_assoc]
    have t : pt s.cuts k+j < tip s.cuts k := by omega
    obtain ⟨j₁,_,w,z⟩ := b (pt s.cuts k+j+1) (Nat.zero_le _) (by omega)
    obtain ⟨d,d'⟩ := ih (Nat.le_of_succ_le y)
    have e := upper_turn v a r p h (Nat.le_add_right _ _) t d w d' z
    subst j₁
    exact ⟨w,z⟩
end NR53.Wedge.Spin.Deferred.Ledger.Masks.Script
end

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Mid.Shelf
open NR53 NR53.Branched NR53.Branched.UpperFile
open Matrix Finset Skew Wedge Spin Spin.Deferred Front
variable {F : Type} [Field F] [DecidableEq F]
variable {x : Shelf F}
variable {r : Bool} {root ρ ρ' : Fin x.width → Fin x.width}
  {c : Upper (Fin x.width)} {π p q : Fin x.width → ℤ} {s : Fin x.width → Bool}
  {Δ : Set (Fin x.width)} {Z W : List (Fin x.width)} {w b : ℤ}
  {P₀ P₁ : FamilyOut F (Fin x.width)}
  {A C H : Form F (Fin x.width → F)}
  {A₀ A₁ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F)}
  {t y : Ext F (Fin x.width → F)}

section
open Refill Spin.Crop Restitch

/-- A proof-only layout keeps the prescribed deletions outside the active part. -/
def entire (x : Shelf F) : Branched.Shrink F :=
  (Restart.sort (fun _ => true) x.1.1.1.2.1 x.width,x.1)

abbrev allWidth (x : Shelf F) := x.entire.width

theorem Ok.ordered (g : Ok x c root ρ π q s P₁ A₁ C) :
    ∃ e : Fin x.allWidth ↪ Fin x.width,
      Assign x.entire.1 e s ∧ Function.Surjective e := by
  obtain ⟨e,v,u⟩ := Restart.sorted (fun _ => true) x.1.1.1.2.1 x.width
  have f : (fun i : Fin x.width => x.1.1.1.2.1 i.val) = s := funext g.values.color
  rw [f] at v
  exact ⟨e,v,fun i => (u i).mpr rfl⟩

def allKeys (x : Shelf F) : Mem ℕ :=
  tab 0 x.allWidth (fun i => x.entire.pos (x.owner (x.entire.label i)))

def unfolded (x : Shelf F) := file x.entire x.allKeys

theorem Ok.expanded (g : Ok x c root ρ π q s P₁ A₁ C)
    {e : Fin x.allWidth ↪ Fin x.width}
    (v : Assign x.entire.1 e s) (u : Function.Surjective e)
    (partners : Partners c.zone) (pr : Priority x.unfolded x.allWidth) :
    (Refill.tag x.unfolded x.allWidth).Span 0 x.unfolded.count Set.univ ∧
    ∀ m < x.unfolded.count, TraceRun.LinkAt x.unfolded x.allWidth m := by
  choose φ t using (fun i => u (root (e i)))
  have r : ∀ i, e i ∈ c.hidden → e (φ i) = ρ (e i) :=
    fun i m => (t i).trans (same_hidden g.labels m)
  have key (i : Fin x.allWidth) : x.unfolded.root i.val = (φ i).val := by
    change x.allKeys i.val = _
    rw [allKeys,tab_in _ _ i.isLt,v.addr,g.names,← t]
    exact v.pos _
  have room : c.zone ⊆ Set.range e := fun i _ => u i
  have t₀ := g.tape
  have v₀ := g.leaves
  have fees : leafFees x.width x.1.1 = π := funext g.fees
  rw [← fees] at t₀ v₀
  obtain ⟨d,Q,G,y,z,_,_⟩ := v.upperBuild g.values room t₀ g.length g.openAt rfl r
  have a := g.labels.restrict y t r
  have b := y.fits v₀ room
  have w : signs s ∘ e = tones x.allWidth x.entire.rows := by
    change signs (s ∘ e) = _
    rw [v.rows_first];rfl
  erw [w,← v.fees] at b
  have pp : Partners d.zone := by
    intro i h
    obtain ⟨k,l,v⟩ := partners _ (mt y.full.mem.mpr h)
    obtain ⟨j,rfl⟩ := u k
    exact ⟨j,mt y.full.mem.mp l,fun h => v (congrArg e h)⟩
  have num : x.unfolded.count = d.nodes := g.length.trans y.nodes.symm
  have m := z.kept.taped.span
  rw [zero_add,← num] at m
  refine ⟨⟨fun _ _ _ _ _ => Set.mem_univ _,m.active,m.nested⟩,?_⟩
  intro i l
  exact TraceRun.upper_links (x:=x.unfolded) z key a b (fun _ _ => rfl) (fun _ _ => rfl)
    (by intro j h; omega) (z.kept.taped.built.surface (y.full.blank g.openAt))
    pr pp (Nat.zero_le _) (by rwa [zero_add,← num])


open NR53.Wedge.Spin.Deferred.Ledger.Masks
variable {t₀ : Script} {f : Grid F} {grades : ℕ → ℤ}

theorem Ok.steady (g : Ok x c root ρ π q s P₁ A₁ C)
    (pair : Partners c.zone)
    (b : Upper.Kept (WrittenAt (t₀.session x.width f)) true 0 c ρ π q (signs s) P₁ A₁)
    (eq : x.old = t₀.refreshed x.width f)
    (width : t₀.width = x.width)
    (fees : ∀ i : Fin x.width, t₀.prices i.val = π i)
    (good : Correct t₀.1)
    (m : Marks (t₀.session x.width f) grades 0 c.nodes c.zone (signs s))
    (u : t₀.Regular (signs s) grades) : t₀.Chains x.width f := by
  obtain ⟨e,z,y⟩ := g.ordered
  have room : c.zone ⊆ Set.range e := fun i _ => y i
  have ct : x.old.1 = t₀.count := congrArg Prod.fst eq
  have sl : Slots e (t₀.tape x.width f) (Refill.tag x.unfolded x.allWidth) := by
    rw [Script.tape,← eq]
    exact z.slots
  have showAt (o) (h : o < t₀.count) : Appears (t₀.session x.width f) o c.zone :=
    shown_upper b.taped (Nat.zero_le _) (by rwa [zero_add,← g.length,ct])
  have ink : Script.Inked t₀ f x.unfolded e c.zone :=
    ⟨ct,room,fun i h => Script.pass sl room (showAt i (h.trans_eq ct))⟩
  have pr := ink.priority width (fun i _ => (congrFun z.fees i).trans ((g.fees _).trans (fees _).symm))
  obtain ⟨current,links⟩ := g.expanded z y pair pr
  have tr : Projected (t₀.session x.width f) (signs s) [] x.unfolded e c.zone := by
    refine ⟨room,ct,?_,fun i h => Script.pass sl room (showAt i h),current,links⟩
    intro i _
    have w : signs s ∘ e = tones x.allWidth x.unfolded.rows := by
      change signs (s ∘ e) = tones x.allWidth x.entire.rows
      rw [z.rows_first]; rfl
    simp [← w,sideAt,onSide]
  rw [← g.length,ct] at m
  exact Script.upper_steady good width tr u m

end
end NR15.Root.Mid.Shelf
