import NR15.Pine.Down
import NR15.Mast.Plain
import NR53.TieLabMidObserver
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
variable {ys : List (Slip F (Fin n))}

theorem firm (z : Distinct n f) (w : Read (orderTag n f) 0 ys) :
    Spin.Fold.fold ys = ys := by
  induction ys with
  | nil => rfl
  | cons c ys ih =>
    rw [Read,Nat.zero_add,has_note] at w
    rw [Spin.Fold.fold,ih w.2]
    cases ys with
    | nil => rfl
    | cons b ys =>
      have h := w.2
      rw [Read,Nat.zero_add,has_note] at h
      rw [Spin.Fold.insert,ite_eq_right]
      intro d
      have q : Old.area n f (b::ys).length = c.domain := Set.ext w.1.2.area
      have p : Old.area n f ys.length = b.domain := Set.ext h.1.2.area
      have e : (f.2.1.2 (b::ys).length).1 = c.center.val := w.1.2.pin
      have m : (f.2.1.2 ys.length).1 = b.center.val := h.1.2.pin
      have l := z _ w.1.1 _ h.1.1 (q.trans (d.2.trans p.symm))
        (e.trans ((congrArg Fin.val d.1).trans m.symm))
      simp at l

theorem match_note {c : Slip F (Fin n)} (y : Note n (fetch f k) c)
    (v : Note n (fetch g k) c) (i : Fin n) :
    (i ∈ Old.area n f k ↔ i ∈ Old.area n g k) ∧
      item f k i.val = item g k i.val := by
  have p : (f.2.1.2 k).1 = (g.2.1.2 k).1 := y.pin.trans v.pin.symm
  have q : (f.2.1.2 k).2.2.2.1 = (g.2.1.2 k).2.2.2.1 := y.time.trans v.time.symm
  have e : f.2.2 k i.val = g.2.2 k i.val := (y.row i).trans (v.row i).symm
  exact ⟨(y.area i).trans (v.area i).symm,by simp only [item,p,q,e]⟩

theorem from_read (v : Read (orderTag n f) 0 ys) (w : Read (orderTag n g) 0 ys) (i : Fin n) :
    code f i.val ys.length = code g i.val ys.length := by
  induction ys with
  | nil => rfl
  | cons c ys ih =>
    rw [Read,Nat.zero_add,has_note] at v w
    obtain ⟨e,b⟩ := match_note v.1.2 w.1.2 i
    rw [List.length_cons]
    by_cases a : i ∈ Old.area n f ys.length
    · rw [at_head a,at_head (e.mp a),b,ih v.2 w.2]
    rw [Cedar.skipped a,Cedar.skipped (mt e.mpr a),ih v.2 w.2]

open NR53.Branched.Reduce.Peel

theorem after_clean (d : Distinct n f) (b : Stack n f ys) (u : Mast.Plain ys)
    (x : Tableau F) :
    Agree n f (removed n x f).2 f.1 (removed n x f).2.1 := by
  have t : Partners id (twos (Spin.Fold.fold ys)) := by rw [u.compact.empty];simp [Partners]
  have l := Reduce.stack b.2 b.1
  have m : Stack n (removed n x f).2 (broad (Spin.Fold.fold ys)) :=
    (Reduce.Peel.gather (π:=fun i => x.2 i.val) l t (p₀:=x.2) (fun _ => rfl)).1
  rw [firm d b.2,u.clear] at m
  intro i
  rw [m.1,b.1]
  exact from_read b.2 m.2 i

theorem cleaned (s : FullRecord n f a h) (y : Archive n g a h) (v : Distinct n g)
    (b : Stack n f ys) (u : Mast.Plain ys) (x : Tableau F) (d : Shape n (removed n x f).2) :
    FullRecord n (removed n x f).2 a h :=
  ⟨d,fun i => ((after_clean (unjoined s y v) b u x) i).symm.trans (s.2 _)⟩


end NR15.Pine
