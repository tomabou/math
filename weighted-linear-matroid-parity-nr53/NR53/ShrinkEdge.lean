import NR53.ShrinkData

/-! Validity of the reordered physical tableau and fees at every retained axis. -/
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

namespace Assign
variable (z : Assign x.1 e s)

include z

theorem room (i : Fin m) : i.val < x.width := i.isLt.trans_eq z.size.symm

theorem addr (i : Fin m) : x.label i.val = (e i).val := z.label _

theorem color (i : Fin m) : x.table.1.2.1 i.val = s (e i) := by
  change tab false x.width (fun i => decide (i < x.rows)) i.val = _
  rw [tab_in _ _ (z.room i)]
  exact Bool.eq_iff_iff.mpr ((decide_eq_true_iff).trans (z.row i))

theorem fees : leafFees m x.table = leafFees n x.2.1 ∘ e := by
  funext i
  change tab 0 x.width (fun i => x.2.1.2 (x.label i)) i.val = _
  rw [tab_in _ _ (z.room i),z.addr]
  rfl

theorem board (b : Flip.Encodes x.2.1.1 C s) :
    Flip.Encodes x.table.1 (C.submatrix e e) (s ∘ e) := by
  refine ⟨z.size,z.color,?_,b.alt.pull _,b.graded.sub _⟩
  intro i j h
  change x.block i.val j.val = _
  rw [Shrink.block,rectangle_in _ ((z.row i).mpr h) (z.room j),z.addr,z.addr]
  exact b.row _ _ h

end Assign

/-! Physical reading of a saved contact block. Both entries on the row side and on the column side are zero by the local grading condition. -/
section
variable {B : Form F (Fin m → F)} {b : Fin m → ℤ} {t₀ : Replace.Packet F} {y : Tableau F}
  {V : Set (Fin m)} {R : Mem (Grid F)} {D : Grid F}
open Front

def rowBits (m d : ℕ) (i : Fin m) := decide (i.val < d)
def tones (m d : ℕ) := signs (rowBits m d)

def StoredAt (m d : ℕ) (R : Mem (Grid F)) (o : ℕ)
    (V : Set (Fin m)) (B : Form F (Fin m → F)) :=
  ∀ i ∈ V, i.val < d → ∀ k ∈ V,
    R o i.val k.val = if k.val < d then 0 else B.val (axis F i) (axis F k)

theorem StoredAt.get (z : StoredAt m d R o V B) (l : Wedge.Legal b (tones m d) B)
    {y : Data F} (v : y.1.2 = d) (q : y.2.2.1 = R o) (a : i ∈ V) (c : k ∈ V) :
    edge y i.val k.val = B.val (axis F i) (axis F k) := by
  rw [edge,v,q]
  by_cases h : i.val < d
  · rw [ite_eq_left h,z _ a h _ c]
    split
    next r =>
      symm
      by_contra! u
      have t := (l _ _ u).2
      simp [tones,signs,rowBits,h,r] at t
    rfl
  rw [ite_eq_right h]
  split
  next r =>
    rw [z _ c r _ a,ite_eq_right h,zero_sub,B.skew (axis F i)]
  next r =>
    symm
    by_contra! u
    have t := (l _ _ u).2
    simp [tones,signs,rowBits,h,r] at t

theorem Assign.rows_first (z : Assign x.1 e s) : s ∘ e = rowBits m x.rows := by
  funext i
  exact (Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (z.row i))).symm

def ordered (m d : ℕ) (y : Tableau F) (t : Replace.Packet F) : Contacts.Remap.Work F :=
  let a := tab 0 m id
  ((boundPacket m t,y.2,y.1.2.1,y.1.2.2),d,a,a)

theorem Assign.ordered_eq (z : Assign x.1 e s) :
    x.order = ordered m x.rows x.table x.archive := by
  have k : m = x.width := z.size.symm
  rw [k]
  rfl

/-! Use identity address tables on the already compacted input and produce stack-ready contact rows. -/
namespace Ordered
variable {Y : Tableau F} {T : Replace.Packet F}

theorem loc (Y : Tableau F) (T : Replace.Packet F) (m d : ℕ) (i : Fin m) :
    (ordered m d Y T).loc (Equiv.refl (Fin m)) i = i.val :=
  tab_in _ _ i.isLt

theorem placed (h : Flip.Encodes Y.1 C (rowBits n d)) (T : Replace.Packet F) :
    (ordered n d Y T).Placed (Equiv.refl (Fin n)) Set.univ := by
  refine ⟨fun i _ => ?_,fun i _ => ?_,fun i _ => ?_⟩
  · rw [loc]; exact i.isLt
  · rw [loc]; exact tab_in _ _ i.isLt
  · rw [loc]
    change i.val < d ↔ Y.1.2.1 i.val = true
    rw [h.color i,rowBits,decide_eq_true_eq]

theorem stored (z : leafBits m Y = rowBits m d) (u : (ordered m d Y T).Saved (Equiv.refl (Fin m)) Set.univ o V B) :
    StoredAt m d (ordered m d Y T).result o V B := by
  intro i a r k b
  have t (i : Fin m) : (ordered m d Y T).bit (Equiv.refl (Fin m)) i = decide (i.val < d) := congrFun z i
  have e := u i (Set.mem_univ _) ((t i).trans (decide_eq_true r)) k (Set.mem_univ _)
  rw [loc,loc,t,ite_eq_left (And.intro a b)] at e
  simpa only [decide_eq_true_eq] using e

theorem read (h : Flip.Encodes Y.1 C (rowBits n d))
    (t : Spin.Kept (orderTag n T).Known m₀ 0 α π q (tones n d) P₀ A₀)
    (c : T.1 = α.nodes) (b : Spin.Blank α H₀)
    (v : Spin.physical (Spin.forestForm H₀ A₀) = C) :
    let R := (ordered n d Y T).result
    Spin.Routed (orderTag n T) (StoredAt n d R) m₀ 0 α π q (tones n d) P₀ A₀ ∧
      StoredAt n d R T.1 Set.univ H₀ := by
  let x := ordered n d Y T
  let a := Equiv.refl (Fin n)
  have p : leafBits n Y = rowBits n d := funext h.color
  have s : x.color a = tones n d := congrArg signs p
  have u : x.Starts a Set.univ (Spin.forestForm H₀ A₀) := by
    intro i _ e j _ _
    change Y.1.2.1 i.val = true at e
    rw [h.color] at e
    exact (h.row i j e).trans (congrFun (congrFun v.symm i) j)
  rw [← s] at t
  obtain ⟨r,w⟩ := Contacts.Remap.Work.all_saved (placed h T) (Set.subset_univ _) t c u b
  change Spin.Routed _ _ _ _ _ _ _ (x.color a) _ _ at r
  rw [s] at r
  exact ⟨r.map (fun _ _ _ _ _ => stored p),stored p w⟩

end Ordered

end

end NR53.Branched
