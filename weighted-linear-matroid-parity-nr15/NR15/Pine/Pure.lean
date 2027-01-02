import NR15.Pine.Clear

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Pine


open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Branched.Refill NR53.Repair.Actual
open NR53.Repair.Actual.Middle NR53.Front NR15.Cedar
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l r d p : ℕ} [NeZero n]
  {x y : Tableau F} {i j : Fin n} {κ κ' : Replace.Packet F}
  {θ : Bool} {α β : Spin.Structure (Fin n)} {π q s : Fin n → ℤ}
  {P : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {Z Δ : Set (Fin n)} {I : Set ℕ} {μ : Fin n → Prop}


open NR15.Canopy NR53.Phys NR53.Phys.Roll NR53.Phys.Reader.Collect
variable {t u v b m : ℕ} {f g : Replace.Packet F} {a₀ : Entry F}
  {xs : List (Entry F)} {X Y : Refill.File F} {U : Set (Fin n)}
variable {a a' : Fin n → Fin n} {h h' : Fin n → Pile F}

open NR53.Wedge.Spin.Fold NR53.Branched.Reduce
variable {ys zs : List (Slip F (Fin n))} {c : Slip F (Fin n)}

def Calm (μ : Fin n → Prop) (Z : Set (Fin n)) := ∀ i ∈ Z, ¬ μ i

theorem Calm.sub (h : Calm μ Z) (e : U ⊆ Z) : Calm μ U := fun _ m => h _ (e m)

def Separate (n : ℕ) (f : Replace.Packet F) (μ : Fin n → Prop) :=
  ∀ k < f.1, ∀ l < k, Calm μ (Old.area n f k) → Old.area n f k = Old.area n f l →
    (f.2.1.2 k).1 = (f.2.1.2 l).1 → False

theorem separated (s : FullRecord n f a h) (y : Archive n g a h) (v : Separate n g μ) :
    Separate n f μ := by
  intro k d l e w z m
  obtain ⟨r,u,c,p⟩ := paired s y d
  have r₀ := s.1.shield d
  have b := y.form.shield u
  rw [← c.zone] at b
  obtain ⟨i,o,_⟩ := s.1.named _ (e.trans d)
  obtain ⟨q,j,C,_⟩ := p.seek r₀ b e (z.symm ▸ o) o
  have x' := (c.data ⟨i,z.symm ▸ o⟩).1
  have y' := (C.data ⟨i,o⟩).1
  exact v r u q j (c.zone ▸ w) (c.zone.symm.trans (z.trans C.zone))
    (x'.symm.trans (m.trans y'))

def keep (μ : Fin n → Prop) (c : Slip F (Fin n)) : Bool := decide (Calm μ c.domain)

theorem heads (e : Spin.Fold.fold ys = c :: zs) :
    ∃ b xs, ys = b :: xs ∧ b.center = c.center ∧ b.domain = c.domain := by
  cases ys with
  | nil => cases e
  | cons b ys =>
    refine ⟨b,ys,rfl,?_⟩
    rw [Spin.Fold.fold] at e
    generalize Spin.Fold.fold ys = bs at e
    cases bs with
    | nil => cases e; exact ⟨rfl,rfl⟩
    | cons t ts =>
      rw [Spin.Fold.insert] at e
      split at e
      · rename_i h
        cases e
        exact h
      cases e
      exact ⟨rfl,rfl⟩

theorem pure (v : Separate n f μ) (w : Read (orderTag n f) 0 ys) :
    (Spin.Fold.fold ys).filter (keep μ) = ys.filter (keep μ) := by
  induction ys with
  | nil => rfl
  | cons c ys ih =>
    rw [Read,Nat.zero_add,has_note] at w
    rw [Spin.Fold.fold,List.filter_cons,← ih w.2]
    cases eq : Spin.Fold.fold ys with
    | nil => simp [Spin.Fold.insert,List.filter_cons]
    | cons b zs =>
      rw [Spin.Fold.insert]
      split
      · rename_i j
        have x : ¬ Calm μ c.domain := by
          intro h
          obtain ⟨a,xs,rfl,m,t⟩ := heads eq
          have p := w.2
          rw [Read,Nat.zero_add,has_note] at p
          have q : Old.area n f (a::xs).length = c.domain := Set.ext w.1.2.area
          have g : Old.area n f xs.length = a.domain := Set.ext p.1.2.area
          have e : (f.2.1.2 (a::xs).length).1 = c.center.val := w.1.2.pin
          have k : (f.2.1.2 xs.length).1 = a.center.val := p.1.2.pin
          exact v _ w.1.1 _ (Nat.lt_succ_self _) (q.symm ▸ h)
            (q.trans (j.2.trans (t.symm.trans g.symm)))
            (e.trans ((congrArg Fin.val (j.1.trans m.symm)).trans k.symm))
        simp [keep,joined,← j.2,x]
      rw [List.filter_cons]


end NR15.Pine
