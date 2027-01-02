import NR53.WideLabUpperLastingCrop
import NR53.Argmax

/-! A changed cut reassigns only the name of its own class. -/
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
open Spin
open NR53.Wedge.Spin.Deferred
variable {ρ : Fin n → Fin n} {c c₁ c₂ : Upper (Fin n)}

theorem rename_real {root' : Fin n → Fin n} (t : α.Pairs (localName root))
    (z : ∀ i ∈ α.zone, root' i = root i)
    (eq : ∀ i j, root' i = root' j ↔ root i = root j) :
    α.Pairs (localName root') := by
  induction α with
  | void => trivial
  | pair j i =>
    obtain ⟨a,b,c⟩ := t
    have d := (z j (.inl rfl)).trans a
    refine ⟨d,(z i (.inr rfl)).trans b,?_⟩
    intro k h
    exact c k (((eq _ _).mp (h.trans d.symm)).trans a)
  | merge _ _ x y =>
    exact ⟨x t.1 (fun i h => z i (.inl h)),y t.2 (fun i h => z i (.inr h))⟩
  | stretchBy _ _ x => exact x t z

theorem Labels.renamed {root' ρ' : Fin n → Fin n}
    (t : Labels root ρ c) (w : ∀ i ∈ c.hidden, root' i = ρ' i)
    (z : ∀ i ∈ c.zone, i ∉ c.hidden → root' i = root i)
    (eq : ∀ i j, root' i = root' j ↔ root i = root j)
    (b : Upper.Build r c ρ π p s P₀ A₀) :
    Labels root' ρ' c := by
  induction b with
  | real m => exact rename_real t (fun i h => z i h (fun q => q.elim)) eq
  | cut => exact fun j h => ⟨w j h,fun k => ((t j h).2 k).trans (eq k j).symm⟩
  | @merge a b _ _ _ _ _ _ _ _ u v d x y =>
    refine ⟨x t.1 (fun i h => w i (.inl h)) ?_,y t.2 (fun i h => w i (.inr h)) ?_⟩
    · intro i m n
      exact z i (.inl m) (fun h => n ((show _ ∨ _ from h).resolve_right
        (fun g => Set.disjoint_left.mp d m (b.hidden_subset g))))
    · intro i m n
      exact z i (.inr m) (fun h => n ((show _ ∨ _ from h).resolve_left
        (fun g => Set.disjoint_left.mp d (a.hidden_subset g) m)))
  | raise _ _ _ _ _ _ _ _ _ x => exact x t w z
  | adjust _ _ f x => exact x (t.congr (fun i h => (f i h).2.2.2.symm)) w z

theorem Labels.cut_at {ρ' : Fin n → Fin n} {Z : List (Fin n)}
    (t : Labels root ρ c) (m : c.Changed ρ ρ' Z) (d : i ∈ c.hidden) :
    root i = ρ i ∧ root (ρ' i) = root i ∧ ρ' i ∈ c.hidden ∧
      (∀ k, root k = root i → k ∈ c.hidden ∧ ρ' k = ρ' i ∧
        (k ∈ Z ↔ root i ≠ ρ' i ∧ (k = root i ∨ k = ρ' i))) := by
  induction c with
  | real => exact d.elim
  | cut l α =>
    obtain ⟨a,u,b,v,h⟩ := m
    obtain ⟨p,q⟩ := t i d
    rw [(h i d).2.1]
    refine ⟨p,(q _).mp v,v,?_⟩
    intro k r
    have z := (q _).mpr r
    refine ⟨z,(h k z).2.1,?_⟩
    rw [p,(h i d).1]
    exact (h k z).2.2
  | merge a b x y =>
    rcases d with d|d
    · obtain ⟨e,g,v,h⟩ := x t.1 m.1 d
      exact ⟨e,g,.inl v,fun k u => ⟨.inl (h k u).1,(h k u).2⟩⟩
    obtain ⟨e,g,v,h⟩ := y t.2 m.2 d
    exact ⟨e,g,.inr v,fun k u => ⟨.inr (h k u).1,(h k u).2⟩⟩
  | rise _ _ x => exact x t m d

/-! A single physical scan determines the new representative of every changed cut. -/
namespace Repoint

abbrev Input := ℕ × Mem ℕ × Mem Bool × Mem Bool

def mark (a : Input) (i : ℕ) : Bool :=
  if a.2.2.1 i then
    if a.2.2.2 i then if i = a.2.1 i then false else true else false
  else false

def step (a : Input) (i : ℕ) (v : Mem ℕ) :=
  if mark a i then store v (a.2.1 i) (i+1) else v

def pass (a : Input) := scan (fun _ => 0) (step a)

def atName (a : Input) (v : Mem ℕ) (i : ℕ) : ℕ :=
  let j := a.2.1 i
  if v j = 0 then j else v j - 1

def labels (a : Input) : Mem ℕ := tab 0 a.1 (atName a (pass a a.1))

theorem paid {J : Type*} {T : J → ℝ} (a : J → Input) (b : Budget T)
    (w : ∀ i, ((a i).1:ℝ) ≤ T i) : Paid F a (fun i => labels (a i)) T := by
  have u := Fixed.var (F:=F) (X:=Input)
  have h := Fixed.var (F:=F) (X:=(Input × ℕ) × Mem ℕ)
  have i := h.fst.snd
  have j := h.fst.fst.snd.fst.get i
  have g := (h.fst.fst.snd.snd.fst.get i).branch
    ((h.fst.fst.snd.snd.snd.get i).branch
      ((i.eq j).by_test (.bit false) (.bit true)) (.bit false)) (.bit false)
  have p := u.fst.payScan ((Fixed.num 0).empty) (g.branch (h.snd.put j (i.inc (.num 1))) h.snd) a b w
  have r := Fixed.var (F:=F) (X:=(Input × Mem ℕ) × ℕ)
  have j' := r.fst.fst.snd.fst.get r.snd
  have k := r.fst.snd.get j'
  have t := Fixed.var (F:=F) (X:=Input × Mem ℕ)
  exact (Paid.input.pair p).seq (t.fst.fst.payTab (.num 0)
    ((k.eq (.num 0)).by_test j' (k.dec (.num 1))) _ b w)

theorem last (a : Input) (v d : ℕ) :
    (pass a d v = 0 ∧ ∀ i < d, mark a i = true → a.2.1 i ≠ v) ∨
      ∃ i < d, mark a i = true ∧ a.2.1 i = v ∧ pass a d v = i+1 := by
  induction d with
  | zero => exact .inl ⟨rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ d ih =>
    change (step a d (pass a d) v = _ ∧ _) ∨ ∃ i < d+1, _ ∧ _ ∧ step a d (pass a d) v = _
    by_cases g : mark a d = true ∧ a.2.1 d = v
    · exact .inr ⟨d,by omega,g.1,g.2,by simp [step,g.1,g.2]⟩
    have z : step a d (pass a d) v = pass a d v := by
      unfold step
      split
      next h => exact store_other _ _ (fun e => g ⟨h,e.symm⟩)
      rfl
    rw [z]
    rcases ih with ⟨r,b⟩|⟨i,l,h,k,u⟩
    · exact .inl ⟨r,fun i l h k => by
        by_cases e : i = d
        · subst i; exact g ⟨h,k⟩
        exact b i (by omega) h k⟩
    exact .inr ⟨i,by omega,h,k,u⟩

/-! The linear-time name scan updates the exact cut representatives and leaves real labels fixed. -/
section
variable {y : Input} {ρ' : Fin n → Fin n} {Z : List (Fin n)}

structure InputOK (y : Input) (root : Fin n → Fin n) (c : Upper (Fin n)) (Z : List (Fin n)) : Prop where
  width : y.1 = n
  id : ∀ i, root (root i) = root i
  key : ∀ i : Fin n, y.2.1 i.val = (root i).val
  hid : ∀ i : Fin n, y.2.2.1 i.val = true ↔ i ∈ c.hidden
  selected : ∀ i : Fin n, y.2.2.2 i.val = true ↔ i ∈ Z

theorem InputOK.valid (u : InputOK y root c Z) (i : Fin n) :
    mark y i.val = true ↔ i ∈ c.hidden ∧ i ∈ Z ∧ i ≠ root i := by
  simp [mark,u.hid,u.selected,u.key,Fin.val_inj]

theorem InputOK.on (u : InputOK y root c Z) (t : Labels root ρ c)
    (m : c.Changed ρ ρ' Z) (h : i ∈ c.hidden) : labels y i.val = (ρ' i).val := by
  obtain ⟨_,r,h',m'⟩ := t.cut_at m h
  rw [labels,tab_in _ _ (i.isLt.trans_eq u.width.symm),atName,u.key,u.width]
  rcases last y (root i).val n with ⟨z,g⟩|⟨j,b,d,k,p⟩
  · simp only [z,↓reduceIte]
    by_cases w : root i = ρ' i
    · rw [w]
    exfalso
    have f := ((m' _ r).2.2).mpr ⟨w,.inr rfl⟩
    have v := (u.valid (ρ' i)).mpr ⟨h',f,fun q => w (r.symm.trans q.symm)⟩
    exact g _ (ρ' i).isLt v ((u.key _).trans (congrArg Fin.val r))
  let a : Fin n := ⟨j,b⟩
  obtain ⟨_,f,w⟩ := (u.valid a).mp d
  have e : root a = root i := Fin.ext ((u.key a).symm.trans k)
  have g : a = ρ' i := (((m' _ e).2.2).mp f).2.resolve_left (fun q => w (q.trans e.symm))
  simpa [p] using congrArg Fin.val g

theorem InputOK.off (u : InputOK y root c Z) (t : Labels root ρ c)
    (m : c.Changed ρ ρ' Z) (h : i ∉ c.hidden) : labels y i.val = (root i).val := by
  rw [labels,tab_in _ _ (i.isLt.trans_eq u.width.symm),atName,u.key,u.width]
  rcases last y (root i).val n with ⟨z,_⟩|⟨j,b,d,k,_⟩
  · simp [z]
  let a : Fin n := ⟨j,b⟩
  have f := ((u.valid a).mp d).1
  have e : root a = root i := Fin.ext ((u.key a).symm.trans k)
  exact (h ((t.cut_at m f).2.2.2 i e.symm).1).elim

theorem InputOK.result (u : InputOK y root c Z) (t : Labels root ρ c)
    (m : c.Changed ρ ρ' Z) (b : Upper.Build r c ρ π p s P₀ A₀) :
    ∃ root' : Fin n → Fin n, Labels root' ρ' c ∧
      (∀ i : Fin n, labels y i.val = (root' i).val) ∧
      (∀ i, root' (root' i) = root' i) ∧
      (∀ i, root (root' i) = root i) ∧
      (∀ i ∉ c.hidden, root' i = root i) := by
  classical
  let root' := fun i => if i ∈ c.hidden then ρ' i else root i
  have h (i) (d : i ∈ c.hidden) : root' i = ρ' i := ite_eq_left d
  have g (i) (d : i ∉ c.hidden) : root' i = root i := ite_eq_right d
  have agree (i : Fin n) : labels y i.val = (root' i).val := by
    by_cases d : i ∈ c.hidden
    · rw [h i d];exact u.on t m d
    rw [g i d];exact u.off t m d
  have same (i) : root (root' i) = root i := by
    by_cases d : i ∈ c.hidden
    · rw [h i d];exact (t.cut_at m d).2.1
    rw [g i d];exact u.id i
  have eq (i j) : root' i = root' j ↔ root i = root j := by
    constructor
    · intro k
      exact (same i).symm.trans ((congrArg root k).trans (same j))
    intro k
    apply Fin.ext
    rw [← agree,← agree,labels,tab_in _ _ (i.isLt.trans_eq u.width.symm),
      tab_in _ _ (j.isLt.trans_eq u.width.symm)]
    simp only [atName,u.key,k]
  exact ⟨root',t.renamed h (fun i _ d => g i d) eq b,agree,
    fun i => (eq _ _).mpr (same i),same,g⟩

end

end Repoint

end NR53.Branched.Refill
