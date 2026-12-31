import NR53.WideLabUpperRepointValid
import NR53.FlipFixed

/-! Separate the new cut self-contacts and the clean visible rectangle. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
open Matrix Finset Skew Wedge
variable {F : Type} [Field F] [DecidableEq F] {n m r p h d o : ℕ}
variable {x : Shrink F} {e : Fin m ↪ Fin n} {a : Addresses}
  {s : Fin n → Bool} {i j k : Fin m} {C : Matrix (Fin n) (Fin n) F}
  {π q : Fin n → ℤ} {m₀ : Bool} {α : Spin.Structure (Fin n)}
  {P₀ : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)}
variable {B : Form F (Fin m → F)} {b : Fin m → ℤ} {t₀ : Replace.Packet F} {y : Tableau F}
  {V : Set (Fin m)} {R : Mem (Grid F)} {D : Grid F}
open Front
open Spin.Crop
open Spin.Deferred
variable {c₁ : Upper (Fin n)} {c₂ : Upper (Fin m)} {ρ root : Fin n → Fin n}
  {ν root' : Fin m → Fin m}
namespace UpperFile
open Spin
variable {u : Refill.Repoint.Input} {b₀ : Flip.Board F}
  {z : List (Fin n)} {D₀ : Form F (Fin n → F)}

theorem inside (d : Refill.Labels root ρ c₁) (i j : Fin n) :
    c₁.internal i j ↔ i ∈ c₁.hidden ∧ root j = root i := by
  induction c₁ with
  | real => exact iff_of_false (fun h => h.elim) (fun h => h.1.elim)
  | cut _ α => exact ⟨fun h => ⟨h.1,((d i h.1).2 j).mp h.2⟩,
      fun h => ⟨h.1,((d i h.1).2 j).mpr h.2⟩⟩
  | merge a b x y =>
    rw [Upper.internal,Upper.hidden,x d.1,y d.2,Set.mem_union]
    exact ⟨fun e => e.elim (fun h => ⟨.inl h.1,h.2⟩) (fun h => ⟨.inr h.1,h.2⟩),
      fun e => e.1.elim (fun h => .inl ⟨h,e.2⟩) (fun h => .inr ⟨h,e.2⟩)⟩
  | rise _ _ x => exact x d

def within (u : Refill.Repoint.Input) (i j : ℕ) : Bool :=
  if u.2.2.1 i then decide (u.2.1 j = u.2.1 i) else false

theorem within_iff (d : Refill.Labels root ρ c₁) (a : Refill.Repoint.InputOK u root c₁ z)
    (i j : Fin n) : within u i.val j.val = true ↔ c₁.internal i j := by
  simp [inside d,within,a.key,a.hid,Fin.val_inj]

def entries (u : Refill.Repoint.Input) (x : Flip.Board F) (h : Bool) (a : Ids) : Grid F :=
  rectangle a.1 x.1 (fun i j => if within u (a.2 i) j = h then x.2.2 (a.2 i) j else 0)

def prune (u : Refill.Repoint.Input) (x : Flip.Board F) (h : Bool) : Flip.Board F :=
  let a := enumerate x.2.1 x.1
  (x.1,x.2.1,Flip.writeRows a.2 (entries u x h a) a.1)

theorem prune_correct {K : Form F (Fin n → F)} {h : Bool}
    (a : Flip.Encodes b₀ C s)
    (q : ∀ i j : Fin n, (if within u i.val j.val = h then C i j else 0) = Spin.physical K i j) :
    Flip.Encodes (prune u b₀ h) (Spin.physical K) s := by
  let g := enumerate b₀.2.1 b₀.1
  have w : Lists b₀.2.1 b₀.1 g := enumerate_spec _ _
  refine ⟨a.size,a.color,?_,K.table_alt _,?_⟩
  · intro i j e
    obtain ⟨k,m,v⟩ := w.all i.val (i.isLt.trans_eq a.size.symm) ((a.color i).trans e)
    change Flip.writeRows g.2 (entries u b₀ h g) g.1 i.val j.val = _
    rw [← v,Flip.writes _ w.inject k m,entries,rectangle_in _ m (j.isLt.trans_eq a.size.symm),
      v,a.row i j e]
    exact q i j
  intro i j t
  exact a.graded i j (fun e => t (by rw [← q i j,e];simp))

theorem separate {ρ' : Fin n → Fin n}
    (d : Refill.Labels root ρ c₁) (a : Refill.Repoint.InputOK u root c₁ z)
    (m : Upper.Display m₀ c₁ ρ' π q (signs s) P₀ A₀ H₀)
    (v : Upper.Residue c₁ π (signs s) D₀)
    (k : Flip.Encodes b₀ (Spin.physical (D₀.plus (forestForm H₀ A₀))) s) :
    Flip.Encodes (prune u b₀ false) (Spin.physical (forestForm H₀ A₀)) s ∧
      Flip.Encodes (prune u b₀ true) (Spin.physical D₀) s := by
  have e (i j : Fin n) : Spin.physical (D₀.plus (forestForm H₀ A₀)) i j =
      Spin.physical D₀ i j + Spin.physical (forestForm H₀ A₀) i j := rfl
  constructor <;> apply prune_correct k <;> intro i j <;> rw [e]
  all_goals
    by_cases h : within u i.val j.val = true
    · have t : Spin.physical (forestForm H₀ A₀) i j = 0 := m.off ((within_iff d a i j).mp h)
      simp [h,t]
    have t : Spin.physical D₀ i j = 0 := by
      by_contra g
      exact h ((within_iff d a i j).mpr (v.whereAt i j g))
    simp [t,Bool.eq_false_iff.mpr h]

/-! Both sheets are computed by scanning just the allocated rows. -/
abbrev Request (F : Type) := Refill.Repoint.Input × Flip.Board F

def detail (z : Request F × Ids) (h : Bool) (i j : ℕ) :=
  if within z.1.1 (z.2.2 i) j = h then z.1.2.2.2 (z.2.2 i) j else 0

theorem fixed_detail (h : Bool) :
    Fixed F (fun i : ((Request F × Ids) × ℕ) × ℕ =>
      detail i.1.1 h i.1.2 i.2) := by
  have v := Fixed.var (F:=F) (X:=((Request F × Ids) × ℕ) × ℕ)
  have x := v.fst.fst.fst.fst
  have i := v.fst.fst.snd.snd.get v.fst.snd
  have a := (x.snd.snd.fst.get i).branch
    ((x.snd.fst.get v.snd).eq (x.snd.fst.get i)) (.bit false)
  have g := (v.fst.fst.fst.snd.snd.snd.get i).get v.snd
  cases h
  · have p : Fixed F (fun i : ((Request F × Ids) × ℕ) × ℕ =>
        within i.1.1.1.1 (i.1.1.2.2 i.1.2) i.2) := a
    exact (p.branch (.lit 0) g).congr (by
      intro z
      unfold detail
      cases within z.1.1.1.1 (z.1.1.2.2 z.1.2) z.2 <;> rfl)
  · exact a.branch g (.lit 0)

def visible (x : Request F) := enumerate x.2.2.1 x.2.1

theorem paid_prune {J : Type*} {T : J → ℝ} (h : Bool) (x : J → Request F)
    (b : Budget T) (w : ∀ i, ((x i).2.1:ℝ) ≤ T i)
    (m : ∀ i, ((visible (x i)).1:ℝ) ≤ T i)
    (k : ∀ i, ((visible (x i)).1:ℝ)*(x i).2.1 ≤ T i) :
    Paid F x (fun i => prune (x i).1 (x i).2 h) T := by
  have v := Fixed.var (F:=F) (X:=Request F)
  have a := Fixed.var (F:=F) (X:=Request F × ℕ)
  have y : Paid F x (fun i => visible (x i)) T :=
    v.snd.fst.enumerate (a.fst.snd.snd.fst.get a.snd) x b w
  let j := fun i => (x i,visible (x i))
  have t := Fixed.var (F:=F) (X:=Request F × Ids)
  have q := Fixed.payRect t.snd.fst t.fst.snd.fst (fixed_detail h) j b
    (fun i => ⟨m i,w i,k i⟩)
  have f := (Paid.input.pair y).seq q
  have g := (y.pair f).seq (Flip.paid_write _ b m)
  exact Paid.input.snd.fst.pair (Paid.input.snd.snd.fst.pair g)

end UpperFile

end NR53.Branched
