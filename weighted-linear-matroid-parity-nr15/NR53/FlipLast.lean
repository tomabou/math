import NR53.FlipNames
import NR53.FlipSelectPay

/-! Scalar masks on the pair and singleton numbers describe exactly the principal support, including coordinates discarded in earlier rounds. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
open Finset Matrix Skew Skew.Hubs Wedge Front
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {d : Mem ℕ} {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}
variable [DecidableEq F] {z : Depot F} {live : Mem Bool}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
open scoped symmDiff
variable {V Y : Selection p} {Z : Selection r} {x : Fin n}
variable {a : Layout p S n} {π : Fin n → ℤ}
open Ordinary
variable {v : Addr} {l u : Answer} {o : Switch}

theorem Names.bits_at (q : Names a v) (b : Masks l J S) (c : Masks u K T) (i : Fin n) :
    bits ((p,r,n),v,l,u) i.val = true ↔ i ∈ a.used (J ∆ K) T := by
  simp only [bits,united,tab_in _ _ i.isLt,Bool.or_eq_true,scatter_spec,Layout.used,
    List.mem_append,a.real,a.single]
  constructor
  · rintro ((⟨j,t,e,y⟩|⟨j,t,e,y⟩)|⟨j,t,e,y⟩)
    · exact Or.inl ⟨⟨j,t⟩,(b.pairs c _).mp e,false,
        Fin.ext (y.symm.trans (q.tip ⟨j,t⟩))⟩
    · rw [addr2,tab_in _ _ t] at y
      exact Or.inl ⟨⟨j,t⟩,(b.pairs c _).mp e,true,
        Fin.ext (y.symm.trans (q.other ⟨j,t⟩))⟩
    · have z := (b.singles c ⟨j,t⟩).mp e
      exact Or.inr ⟨⟨_,z.1⟩,z.2,Fin.ext ((q.one ⟨_,z.1⟩).symm.trans y)⟩
  · rintro (⟨j,t,(_|_),rfl⟩|⟨j,t,rfl⟩)
    · exact .inl (.inl ⟨_,j.isLt,(b.pairs c _).mpr t,q.tip j⟩)
    · exact .inl (.inr ⟨_,j.isLt,(b.pairs c _).mpr t,by
        rw [addr2,tab_in _ _ j.isLt,q.other j]⟩)
    · exact .inr ⟨_,j.val.isLt,(b.singles c _).mpr ⟨j.property,t⟩,q.one j⟩

def renumber (o : Switch) (s : Mem ℤ) :=
  tab 0 o.1.2.2 (fun i => if bits o i then 0-s i else s i)

theorem Names.negate (q : Names a v) (b : Masks l J S) (c : Masks u K T) (s : Mem ℤ) :
    (fun i : Fin n => renumber ((p,r,n),v,l,u) s i.val) =
      Spin.twist (a.used (J ∆ K) T) (fun i => s i.val) := by
  funext i
  rw [renumber,tab_in _ _ i.isLt,Spin.twist]
  simp [q.bits_at b c]

/-! A pivot of the physical form preserves all future support and price queries. Iteration uses only the new board, the signed price array, original addresses and scalar masks. -/
section
open Phase
variable {d : ℕ} {side : Fin n → Bool}

abbrev Tableau (F : Type) := Flip.Board F × Mem ℤ
abbrev Revision (F : Type) := Switch × Tableau F
def instruction (x : Revision F) : Flip.Request F := (x.2.1,bits x.1)
def replace (x : Revision F) : Tableau F := (Flip.run (instruction x),renumber x.1 x.2.2)

structure Holds (A : Mat F r p) (w : Fin p → ℤ) (L : Prices r h) (J : Selection p)
    (S : Selection r) (a : Layout p S n) (d : ℕ) (v : Addr) (l : Answer)
    (x : Tableau F) : Prop where
  names : Names a v
  mask : Masks l J S
  form : ∃ (C : Matrix (Fin n) (Fin n) F) (side : Fin n → Bool),
    BaseForm A J S a C ∧ Flip.Encodes x.1 C side ∧ Fintype.card {i // side i = true} = d
  cost : Rates a J w L (fun i => x.2 i.val)

variable {x : Tableau F}
def revision (n r p : ℕ) (v : Addr) (l u : Answer) (x : Tableau F) : Revision F :=
  (((p,r,n),v,l,u),x)

theorem Names.valid (q : Names a v) (b : Masks l J S) (c : Masks u K T)
    (g : BaseForm A J S a C) (z : Flip.Encodes x.1 C side)
    (e : Tight A w L J S K T) :
    Flip.Correct (instruction (revision n r p v l u x)) C side (a.used (J ∆ K) T).reverse := by
  refine ⟨z,fun i => ?_,List.nodup_reverse.mpr (a.fresh _ _),?_⟩
  · rw [List.mem_reverse];exact q.bits_at b c i
  · rw [Layout.corners,show {i | i ∈ (a.used (J ∆ K) T).reverse} = a.domain (J ∆ K) T
      from Set.ext (fun i => List.mem_reverse),g.test _ _ e.sub,symmDiff_symmDiff_cancel_left]
    exact e.basis

theorem Holds.next (g : Holds A w L J S a d v l x) (c : Masks u K T)
    (e : Tight A w L J S K T) :
    Holds A w L K T (a.restrict e.sub) d v u (replace (revision n r p v l u x)) := by
  obtain ⟨C,side,m,q,t⟩ := g.form
  obtain ⟨B,k,y,h⟩ := m.pivot g.cost e
  have a' := g.names.valid g.mask c m q e
  refine ⟨g.names.restrict e.sub,c,⟨B,_,y,Flip.correct a' k y.alt,
    (Flip.conserved q.alt q.graded a'.legal).trans t⟩,?_⟩
  change Rates _ _ _ _ (fun i : Fin n => renumber ((p,r,n),v,l,u) x.2 i.val)
  rw [g.names.negate g.mask c]
  exact h

end

/-! Linear setup plus an explicit call to the charged principal pivot. The sign updates are computed element by element. -/
section
variable {I : Type*} {B : I → ℝ}
variable (x : I → Revision F) (b : Budget B)
    (qp : ∀ i, ((x i).1.1.1:ℝ) ≤ B i) (qr : ∀ i, ((x i).1.1.2.1:ℝ) ≤ B i)
    (qn : ∀ i, ((x i).1.1.2.2:ℝ) ≤ B i)

include b qp qr qn

theorem paid_replace
    (z : Paid F (fun i => instruction (x i)) (fun i => Flip.run (instruction (x i))) B) :
    Paid F x (fun i => replace (x i)) B := by
  have a := Paid.input (F:=F) (a:=x) (T:=B)
  have f := a.fst.seq (paid_bits F _ b qp qr qn)
  have t := a.fst.fst.snd.snd.pair (f.pair a.snd.snd)
  let U := ℕ × Mem Bool × Mem ℤ
  have k := Fixed.var (F:=F) (X:=U)
  have g := Fixed.var (F:=F) (X:=U × ℕ)
  have e := g.fst.snd.snd.get g.snd
  have s := (g.fst.snd.fst.get g.snd).branch ((Fixed.int 0).minus e) e
  exact ((a.snd.fst.pair f).seq z).pair (t.seq (Fixed.payTab k.fst (.int 0) s _ b qn))

def revisionTime (s : ℝ) (d : ℕ) (x : Revision F) : ℝ :=
  (x.1.1.1:ℝ) + x.1.1.2.1 + Flip.budget s d x.1.1.2.2

def Sized (x : Revision F) (d : ℕ) :=
  x.2.1.1 = x.1.1.2.2 ∧ Flip.height (Flip.build (instruction x)) ≤ x.2.1.1 ∧
    Flip.height (Flip.build (instruction x)) ≤ 2*d

omit b qp qr qn in
theorem paid_revision (d : I → ℕ) {s : ℝ} (hs : 2 < s)
    (P : ProductSpec F s (fun m k => k ≤ m)) (g : ∀ i, Sized (x i) (d i)) :
    Paid F x (fun i => replace (x i)) (fun i => revisionTime s (d i) (x i)) := by
  have h (i) := Flip.upper hs.le (d i) (x i).1.1.2.2
  apply paid_replace x
  · intro i;simp only [revisionTime];linarith [h i, Nat.cast_nonneg (α:=ℝ) (x i).1.1.1,
      Nat.cast_nonneg (α:=ℝ) (x i).1.1.2.1,Nat.cast_nonneg (α:=ℝ) (x i).1.1.2.2]
  · intro i;simp only [revisionTime];linarith [h i, Nat.cast_nonneg (α:=ℝ) (x i).1.1.1,
      Nat.cast_nonneg (α:=ℝ) (x i).1.1.2.1,Nat.cast_nonneg (α:=ℝ) (x i).1.1.2.2]
  · intro i;simp only [revisionTime];linarith [h i, Nat.cast_nonneg (α:=ℝ) (x i).1.1.1,
      Nat.cast_nonneg (α:=ℝ) (x i).1.1.2.1,Nat.cast_nonneg (α:=ℝ) (x i).1.1.2.2]
  · intro i;simp only [revisionTime];linarith [h i, Nat.cast_nonneg (α:=ℝ) (x i).1.1.1,
      Nat.cast_nonneg (α:=ℝ) (x i).1.1.2.1,Nat.cast_nonneg (α:=ℝ) (x i).1.1.2.2]
  · apply (Flip.uniform (fun i => instruction (x i)) P hs d
      (fun i => (g i).2.1) (fun i => (g i).2.2)).mono
    intro i
    simp only [revisionTime,instruction,(g i).1]
    exact le_add_of_nonneg_left (by positivity)

end

/-! Iteration theorem for the charged exchange. The assumptions talk only about the previous representation and the tight equality, with no code or runtime oracle. -/
section
open Phase
variable {d : ℕ} {side : Fin n → Bool}
variable {x : Tableau F}

theorem Holds.size (g : Holds A w L J S a d v l x) (c : Masks u K T)
    (e : Tight A w L J S K T) : Sized (revision n r p v l u x) d := by
  obtain ⟨C,side,m,q,t⟩ := g.form
  have k := Flip.planned (g.names.valid g.mask c m q e)
  have b := k.width
  rw [t] at b
  refine ⟨q.size,k.sizes.1.trans q.size.ge,b⟩

end

end NR53.Branched
