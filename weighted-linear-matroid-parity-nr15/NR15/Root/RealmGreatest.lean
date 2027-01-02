import NR15.Root.RealmClaim

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [DecidableEq F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}
  {e : ℕ → Hall.Role (Axis I Y) F} {R V H P : Finset ℕ} {j₀ : ℕ}
variable (w : Claim K rank o a S D h W R V e i x P)
include w
variable (d : Delivered K rank o a S W V e i x P b Z)
include d

theorem Claim.foremost (v : Slots.Weak rank b c) (u : U ⊆ W) (q : Nonsingular K (next o a c U)) :
    c i = b i := by
  rcases v i with t|t
  · exact t
  have r := d.rise.trans v
  have m : a i ≠ c i := by
    intro z
    exact ((Or.resolve_left (d.rise i) d.changed.symm).trans t).ne (congrArg _ z)
  have p := extra_tip (I:=I) (o:=o) m
  have h := w.span _ r _ u q
  have y := (w.iff_tip (h p)).mpr rfl
  exact False.elim (w.top _ y tip_pivot (by rw [d.selected]; exact t)
    (w.test y tip_pivot ⟨c,r,p,U,u,q⟩))

theorem Claim.greatest (v : Slots.Weak rank b c) (q : Nonsingular K (next o a c Z)) :
    c = b := by
  have z := w.foremost d v d.available q
  have p := w.span _ d.rise _ d.available d.accepted
  have r := w.span _ (d.rise.trans v) _ d.available q
  have u : a i ≠ c i := by rw [z]; exact d.changed
  have t : tip I c i = x := (tip_eq.mpr ⟨rfl,z⟩).trans d.selected.symm
  rw [w.attempt r u,d.reserved,t] at q
  have y := (w.realm.weak p r v)
  have h : Weak h (priority I rank) (Hall.pieces P V e) (extra I o a c ∩ S) := by
    rw [← d.charged]
    intro l m
    obtain ⟨s,a⟩ := mem_inter.mp m
    rcases y _ s with n|⟨j,t,r,g⟩
    · exact .inl (mem_inter.mpr ⟨n,a⟩)
    exact .inr ⟨_,mem_inter.mpr ⟨t,w.file.yard.all _ a _ r⟩,r,g⟩
  have k := w.ok.greatest inter_subset_right
    (restrict_choice w.file.yard.all (w.realm.choice r)) h q
  apply extra_eq (I:=I) (o:=o) (a:=a)
  have split (X : Finset (Axis I Y)) (s : X ⊆ S ∪ D) : X = X ∩ S ∪ X ∩ D := by
    rw [← inter_union_distrib_left,inter_eq_left.mpr s]
  calc
    _ = _ := split _ r
    _ = extra I o a b ∩ S ∪ extra I o a b ∩ D := by
      rw [k,d.charged,w.limit p d.changed,w.limit r u,t,d.selected]
    _ = _ := (split _ p).symm

end NR15.Root.Board
