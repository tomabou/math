import NR15.Tier.PfStops
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir
open Contacts Finset
open NR53.Branched Rescan.Period Rescan.Period.Partition Phys Wedge Wedge.Recover
open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested
open Matrix Skew
open scoped Classical
variable {n : ℕ} {F : Type} [Field F] [DecidableEq F]
  {α : Structure (Fin n)}
  {π f σ : Fin n → ℤ} {root pin ρ : Fin n → Fin n}
  {s : Fin n → Bool} {r : Bool}
  {P : FamilyOut F (Fin n)}
  {A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)}
  {A : Form F (Fin n → F)} {i j : Fin n}

namespace Fast
variable {u : Supply F} {k l t p : ℕ} {a b : Fin n}
  {w x y z : Fin u.1.2.1}

open NR53.Postorder Split.Pages Split.Pages.Compressed
open Phys.Bands
variable {c d : Fin k} {I : Type*} {T : I → ℝ}


structure Positive (n : ℕ) (u : Supply F) : Prop where
  compact : Bands.Compact n u.2.1 u.1.2
  valid : ∀ t < u.1.2.1, 0 < time u t ∧ ∃ a : Fin n, active u t a.val ∧ pivot u t = a.val

namespace Segments
variable {α₀ : Upper (Fin n)}
theorem plain_positive (e : Spin.Taped (orderTag n u.1.2).Known r t α π f σ P A₀)
    (g : t ≤ p) (y : p < t+α.nodes) : 0 < time u p ∧ ∃ a : Fin n, active u p a.val ∧ pivot u p = a.val := by
  induction e with
  | void | pair => simp [Structure.nodes] at y;omega
  | @merge t a b _ _ _ _ _ _ _ _ _ z ih jh =>
    rw [Structure.nodes,← Nat.add_assoc] at y
    by_cases e : p < t + a.nodes
    · exact ih g e
    exact jh (le_of_not_gt e) y
  | @raise t a _ _ _ _ _ _ j v h _ _ pos held _ _ _ small _ _ entry ih =>
    rw [Structure.nodes,← Nat.add_assoc] at y
    by_cases e : p < t + a.nodes
    · exact ih g e
    have eq : p = t+a.nodes := by omega
    subst p
    exact ⟨lt_of_lt_of_eq pos entry.time.symm,j,(entry.area j).mpr held,entry.pin⟩
  | adjust _ _ _ ih => exact ih g y

theorem all_positive (e : Upper.Taped (orderTag n u.1.2).Known r t α₀ ρ π f σ P A₀)
    (g : t ≤ p) (y : p < t+α₀.nodes) : 0 < time u p ∧ ∃ a : Fin n, active u p a.val ∧ pivot u p = a.val := by
  induction e with
  | real x => exact plain_positive x g y
  | cut => simp [Upper.nodes] at y;omega
  | @merge t a b _ _ _ _ _ _ _ _ _ _ z ih jh =>
    rw [Upper.nodes,← Nat.add_assoc] at y
    by_cases e : p < t + a.nodes
    · exact ih g e
    exact jh (le_of_not_gt e) y
  | @raise t a _ _ _ _ _ _ _ j v h _ _ pos held _ _ _ small _ _ entry ih =>
    rw [Upper.nodes,← Nat.add_assoc] at y
    by_cases e : p < t + a.nodes
    · exact ih g e
    have eq : p = t+a.nodes := by omega
    subst p
    exact ⟨lt_of_lt_of_eq pos entry.time.symm,j,(entry.area j).mpr held,entry.pin⟩
  | adjust _ _ _ ih => exact ih g y


theorem certified (e : Upper.Routed (orderTag n u.1.2) (recall root u.1.2 s u.2.2.2.2)
      r 0 α₀ ρ π f σ P A₀)
    (b : u.1.2.1 = α₀.nodes) (g : Bands.Compact n u.2.1 u.1.2) : Positive n u :=
  ⟨g,fun _ h => all_positive e.kept.taped (Nat.zero_le _) (by rwa [Nat.zero_add,← b])⟩

theorem stamped (g : Positive u.1.1 u) :
    Bands.Compact (carrier u).width u.2.1 (carrier u).1 :=
  Bands.move_bound g.compact rfl rfl rfl

theorem size (g : Positive n u) (h : u.1.1 = n) :
    (ends u).1 ≤ 4*(shade n u).card + 2 := by
  subst n
  exact stops_bound (stamped g)

theorem live (g : Positive n u) (h : u.1.1 = n) (w : Fin u.1.2.1) :
    (field n u w ∩ shade n u).Nonempty := by
  subst n
  obtain ⟨i,b,y⟩ := ((stamped g).live w.isLt).2
  exact ⟨i,mem_inter.mpr ⟨in_field.mpr b,in_shade.mpr y⟩⟩

theorem held (g : Positive n u) (h : u.1.1 = n) (e : home u w = home u x) :
    pivot u w.val = pivot u x.val := by
  subst n
  rcases le_total w x with p|p
  · exact ((stamped g).same x.isLt p (badge_eq e)).2
  exact ((stamped g).same w.isLt p (badge_eq e.symm)).2.symm

theorem keyRows (u : Supply F) (w : Fin u.1.2.1) :
    field u.1.1 u w ∩ shade u.1.1 u = (keyAt u.2.1 (carrier u) w.val).1 := by
  ext i
  rw [mem_inter,in_field,in_shade]
  exact (Bands.in_rows (γ:=Bands.colors u.1.1 u.2.1) (i:=i) (T:=Reduce.Peel.zone u.1.1 (carrier u).1 w.val)).symm

theorem level (h : u.1.1 = n) (e : home u w = home u x) :
    field n u w ∩ shade n u = field n u x ∩ shade n u := by
  subst n
  rw [keyRows,keyRows,badge_eq e]

def schedule (h : Plan n u) (g : Positive n u) : Schedule n u (ends u).1 where
  h := h
  band := home u
  low := lower
  high := upper
  beginAt j := unique (u:=u) ⟨le_rfl,nonempty j⟩
  endAt j := unique (u:=u) ⟨nonempty j,le_rfl⟩
  left w := (covered w).1
  right w := (covered w).2
  mono _ _ e := sorted e (covered _) (covered _)
  held _ _ e := held g h.width e
  level _ _ e := level h.width e
  active := live g h.width
  pivot_in w := by
    obtain ⟨a,b,s⟩ := (g.valid w.val w.isLt).2
    exact ⟨a,in_field.mpr b,s⟩
  positive i y := (g.valid i y).1

end Segments
end Fast
end NR53.Recovery.Mid.Fir
