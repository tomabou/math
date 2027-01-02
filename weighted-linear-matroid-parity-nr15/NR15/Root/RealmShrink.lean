import NR15.Root.RealmLimit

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

def Try (K : Matrix (Axis I Y) (Axis I Y) F) (R V : Finset ℕ)
    (e : ℕ → Hall.Role (Axis I Y) F) (x y : Axis I Y) :=
  ∃ P ⊆ R, Hall.test K V e (pair x y) (Hall.incoming e) P


variable (w : Terminal K rank o a S D h W R V e i)
include w

theorem Terminal.test (m : x ∈ D) (n : x ≠ pivot I o a i)
    (u : Uses K rank o a W x) : Try K R V e (pivot I o a i) x := by
  obtain ⟨b,r,p,Z,t,g⟩ := u
  obtain ⟨c,rfl⟩ := w.last_tip m n
  have y := w.trial m n
  obtain ⟨a₀,q⟩ := next_tip.mp p
  obtain ⟨χ,g₀⟩ := w.color
  obtain ⟨c₀,rc,k,_,Z₀,s,h,v⟩ := project w.yard.form g₀ w.no r g a₀
  have l := w.span _ rc _ (s.trans t) v
  have z : a i ≠ c₀ i := by rwa [k]
  rw [w.attempt l z] at v
  rw [show tip I c i = tip I c₀ i from tip_eq.mpr ⟨rfl,q.trans k.symm⟩] at y ⊢
  exact y.sound inter_subset_right (restrict_choice w.file.yard.all (w.realm.choice l))
    (image_mono _ (s.trans t)) (names_card.trans h) v


theorem Terminal.shrink
    (f : ∀ x ∈ D, x ≠ pivot I o a i → ¬Try K R V e (pivot I o a i) x) :
    Within K rank o a W S := by
  intro b r Z s u
  have m := w.span _ r _ s u
  apply w.omitted m
  by_contra q
  have v := extra_tip (o:=o) (I:=I) q
  have y := (w.iff_tip (m v)).mpr rfl
  exact f _ y tip_pivot (w.test y tip_pivot ⟨b,r,v,Z,s,u⟩)

end NR15.Root.Board
