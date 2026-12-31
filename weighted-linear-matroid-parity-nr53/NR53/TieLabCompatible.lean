import NR53.TieLabIssued

/-! The transformations in the fold preserve both directions of top-level incidence. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Fold.ByOwner
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Fold
open Matrix Finset Module Skew
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "P" => (I → F) × Dual F (I → F)
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
variable {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable [DecidableEq I] {p s q t u d : I → ℤ} {w b : ℤ} {x y : Ext F (I → F)}
  {i j k a : I} {l : ℤ} {X Y : List I} {v : I → F}
  {T U : Ext F (I → F) →ₗ[F] Ext F (I → F)}
  {A : Form F (I → F)} {L : Set I}
variable [Fintype I] {M N : Submodule F (Ext F (I → F))}
  {G R : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable {p' s' q' t' : I → ℤ}
variable {J : Set I}
variable {b' w' : ℤ}
variable {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Z Z' : List I}
variable {h : v j = 1} {δ : I → F} {P₀ Q₀ P₁ : FamilyOut F I}
  {D₀ D₁ : Set (Ext F (I → F))}
variable {Q₁ : FamilyOut F I} {π π' : I → ℤ}
  {z z' : Ext F (I → F)}
variable {α β : Structure I} {r : Bool}
variable {W : List I} {K H : Form F (I → F)}
variable {C Z₀ Z₁ : Form F (I → F)} {ρ : I → I → Prop}
variable {f : Dual F (I → F)} {M₀ M₁ : (I → F) ≃ₗ[F] (I → F)}
open scoped Classical
variable {v' : I → F} {l' : ℤ} {h' : v' j = 1} {o : ℕ}
variable {a b c : Slip F I} {xs ys zs : List (Slip F I)}

section

structure Compatible (α β : Structure I) : Prop extends Similar α β where
  back : ∀ ⦃i k⦄, α.together i k → β.together i k

variable {γ δ : Structure I}

omit [Fintype I] [DecidableEq I] in
theorem Compatible.refl : Compatible α α := ⟨.refl,fun _ _ a => a⟩

omit [Fintype I] [DecidableEq I] in
theorem Compatible.trans (m : Compatible α β) (n : Compatible β γ) : Compatible α γ :=
  ⟨m.toSimilar.trans n.toSimilar,fun _ _ a => n.back (m.back a)⟩

omit [Fintype I] [DecidableEq I] in
theorem Compatible.both (m : Compatible α β) (n : Compatible γ δ) :
    Compatible (.merge α γ) (.merge β δ) :=
  ⟨m.toSimilar.both n.toSimilar,fun _ _ a => Or.imp (fun h => m.back h)
    (fun h => n.back h) (show _ ∨ _ from a)⟩

omit [Fintype I] [DecidableEq I] in
theorem Compatible.lift (m : Compatible α β) :
    Compatible (.stretchBy l α) (.stretchBy l β) := by
  refine ⟨m.toSimilar.lift,?_⟩
  intro i j e
  rw [Structure.together,m.zone]
  exact e

omit [Fintype I] [DecidableEq I] in
theorem Compatible.left : Compatible (.merge α .void) α :=
  ⟨.left,fun _ _ e => Or.elim e id False.elim⟩

omit [Fintype I] [DecidableEq I] in
theorem Compatible.right : Compatible (.merge .void α) α :=
  ⟨.right,fun _ _ e => Or.elim e False.elim id⟩

omit [Fintype I] [DecidableEq I] in
theorem Compatible.join :
    Compatible (.stretchBy l' (.stretchBy l α)) (.stretchBy (l+l') α) :=
  ⟨.join,fun _ _ e => e⟩

def Holds (xs : List (Slip F I)) (α : Structure I) (π p s : I → ℤ)
    (P₀ : FamilyOut F I) (A₀ : Op) :=
  ∃ β Q₀, Ledger xs β π p s Q₀ A₀ ∧ Compatible α β ∧ Parallel Q₀ P₀

end

/-! Fusing two equal-domain shears retains the same top part. -/
theorem fuse (m : Ledger xs α π p s P₀ A₀) (o : ∀ i, s i % 2 = 1)
    (f : xs = b::ys) (d : b.domain = α.zone) (r : b.center = j)
    (g : j ∈ α.zone) (z : K.val = 0) (u : v' j = 1)
    (small : ∀ i ∉ α.zone, v' i = 0) (h : Allowed p s j v') (a : 0 < l') :
    ∃ β Q₀, Ledger (joined ⟨α.zone,j,p j,l',v'⟩ b::ys) β π (stretch p j l') s Q₀
      (A₀.trans (liftAt K j v' u)) ∧ Compatible (.stretchBy l' α) β ∧
      Parallel Q₀ (installed P₀ p K j v') := by
  induction m with
  | void | pair => contradiction
  | merge t w e a b _ _ =>
    exact (strict_both t.under w.under e a b (by rw [f]; exact List.mem_cons_self ..) d).elim
  | @raise xs α π p s P₀ A₀ l k v e A child pos held allow legal off cross low all _ =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj f
    change k = j at r
    subst k
    rw [twice,fold_lifts z e u]
    have vb : ∀ i ∉ α.zone, splice j v v' i = 0 := by
      intro i hi
      have n : j ≠ i := by rintro rfl; exact hi held
      simp [splice,low i hi,small i hi,axis,n]
    have good := rejoin child.clean.built.good o legal allow (all 1 zero_lt_one) pos u h
    exact ⟨_,_,.raise child (add_pos pos a) held (allowed allow h pos u).1 legal off cross vb good,
      .join,fuse_raw z u⟩
  | @adjust xs α π p s π' q t P₀ A₀ old odd eq ih =>
    obtain ⟨β,Q₀,w,c,x⟩ := ih odd f d g small (regional g eq small h)
    refine ⟨β,Q₀,.adjust w odd ?_,c,?_⟩
    · rw [c.zone]
      exact afterwards eq
    · intro b y
      rw [x b y,installed_raw b y,installed_raw b y]

/-! Carry two-sided incidence through the data-dependent insertion of a slip. -/
theorem push (m : Ledger xs α π p s P₀ A₀) (o : ∀ i, s i % 2 = 1)
    (pos : 0 < l) (held : j ∈ α.zone) (allow : Allowed p s j v)
    (legal : Legal p s A) (off : ∀ i ∉ α.zone, A.val (axis F i) = 0)
    (cross : ∀ i k, α.together i k → A.val (axis F i) (axis F k) = 0)
    (small : ∀ i ∉ α.zone, v i = 0)
    (all : ∀ m : ℤ, 0 < m → Realizes (stretch p j m) s
        (installed P₀ p A j v) (stars F j α.zone)) :
    Holds (insert ⟨α.zone,j,p j,l,v⟩ xs) (.stretchBy l α) π (stretch p j l) s
      (installed P₀ p A j v) (A₀.trans (liftAt A j v h)) := by
  have step : Holds (⟨α.zone,j,p j,l,v⟩ :: xs) (.stretchBy l α) π (stretch p j l) s
      (installed P₀ p A j v) (A₀.trans (liftAt A j v h)) :=
    ⟨_,_,.raise m pos held allow legal off cross small all,.refl,fun _ _ => Iff.rfl⟩
  cases xs with
  | nil => exact step
  | cons b ys =>
    rw [insert]
    split
    next e =>
      have d : b.domain = α.zone := e.2.symm
      have z := m.spans (List.mem_cons_self ..) d
      have f := no_contacts off (fun i k g t => cross _ _ (z i k g t))
      exact fuse m o rfl d e.1.symm held f h small allow pos
    exact step

theorem Holds.next (m : Holds xs α π p s P₀ A₀) (o : ∀ i, s i % 2 = 1)
    (pos : 0 < l) (held : j ∈ α.zone) (allow : Allowed p s j v)
    (legal : Legal p s A) (off : ∀ i ∉ α.zone, A.val (axis F i) = 0)
    (cross : ∀ i k, α.together i k → A.val (axis F i) (axis F k) = 0)
    (small : ∀ i ∉ α.zone, v i = 0)
    (all : ∀ m : ℤ, 0 < m → Realizes (stretch p j m) s
        (installed P₀ p A j v) (stars F j α.zone)) :
    Holds (insert ⟨α.zone,j,p j,l,v⟩ xs) (.stretchBy l α) π (stretch p j l) s
      (installed P₀ p A j v) (A₀.trans (liftAt A j v h)) := by
  obtain ⟨β,Q₀,g,e,q⟩ := m
  have a := project q (show ValidAt α.zone Q₀ p s from e.zone ▸ g.clean.built.good)
    o legal allow (all 1 zero_lt_one)
  rw [← e.zone] at held off small a ⊢
  obtain ⟨γ,Q₁,d,c,b⟩ := push (h:=h) g o pos held allow legal off
    (fun _ _ r => cross _ _ (e.cross r)) small a
  exact ⟨γ,Q₁,d,e.lift.trans c,fun w x => (b w x).trans (reflect_raw q w x)⟩

end NR53.Wedge.Spin.Fold.ByOwner
