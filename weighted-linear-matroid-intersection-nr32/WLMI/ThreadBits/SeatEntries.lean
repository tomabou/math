import WLMI.ThreadBits.SeatHeight
import WLMI.ThreadBits.PanelCells

/-! # Expanding a seat to a tableau or to the padded initial journal -/
noncomputable section
namespace WLMI.ThreadBits.Seats
open WLMI.History WLMI.Model WLMI.Gauss WLMI.Copanel WLMI.Skin WLMI.Height WLMI.Layer
open WLMI.Twin (tree Value draw)
open WLMI.PivotBits.TraceCheck (plain cat fork)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n r t u v b j a l p s d : ℕ} {A : Skin.Pack K n r} {x : Copanel.Task K n r}
    {z : Copanel.Seat K n r} {Q : Copanel.Select K n r u} {T : Skin.Kit K n r t}
    {B : MM.Product K n n r v} {F : MM.Family s s s (s+s+d)}
set_option maxRecDepth 4096
set_option maxHeartbeats 240000

open PivotBits (Joint joint_cells Cells)

theorem Small.dictionary (h : Small C z a b) :
    Table C.g (Copanel.dictionary z.N z.f z.g) b := by
  obtain ⟨q,hq,hd,he⟩ := h.norm
  refine ⟨q,hq,hd,?_⟩
  intro i j
  simp only [Copanel.dictionary,Matrix.of_apply]
  cases Wood.position z.f j with
  | none =>
    simp only [Option.map_none,Option.getD_none]
    split
    · rw [mul_one]; exact hd
    · rw [mul_zero]; exact C.g.zero _
  | some k =>
    simp only [Option.map_some,Option.getD_some,mul_neg]
    exact C.g.neg (he k _)

theorem Small.second (h : Small C z a b) : Table C.g (Copanel.second z.N z.f z.g) b :=
  h.dictionary.select (Flag.hi n)

def tableCost (C : Machine K) (r a b : ℕ) := b+(b+a+C.g.loss+r)+C.g.loss

theorem Small.table (h : Small C z a b) :
    Table C.g (Matrix.of (Copanel.table z.Y z.N z.f z.g)) (tableCost C r a b) := by
  have hc := h.dictionary.select (Flag.lo r (n:=n))
  have ht := h.second.times h.y
  rw [Fintype.card_fin] at ht
  obtain ⟨q,hq,hd,he⟩ := ((joint_cells _).mpr hc).both ((joint_cells _).mpr ht)
  refine ⟨q,hq,hd,?_⟩
  intro i j
  simp only [Matrix.of_apply,Copanel.table]
  split
  · exact he _ (.inr ⟨i,_,rfl⟩)
  · exact he _ (.inl ⟨i,_,rfl⟩)

theorem Small.pieces (h : Small C z a b) :
    Joint C.g (PartCells (Far.pieces z)) (a+b+C.g.loss) := by
  have hr := (joint_cells _).mpr h.y
  have hd := (joint_cells _).mpr h.norm
  obtain ⟨q,hq,hw,he⟩ := hr.both hd
  have hn (i j) : C.g.short (a+b+C.g.loss) (q * -z.N i j) := by
    rw [mul_neg]
    exact C.g.neg (he _ (.inr ⟨i,j,rfl⟩))
  refine ⟨q,hq,hw,?_⟩
  rintro _ (⟨i,j,rfl⟩|⟨e,j,rfl⟩)
  · simp only [Matrix.of_apply,Far.pieces,Far.left,Half.join]
    cases finSumFinEquiv.symm j with
    | inr k => exact hn k _
    | inl k =>
      change C.g.short _ (q * Copanel.dictionary z.N z.f z.g i (Flag.hi n k))
      simp only [Copanel.dictionary,Matrix.of_apply]
      cases Wood.position z.f (Flag.hi n k) with
      | some k => exact hn k _
      | none =>
        simp only [Option.map_none,Option.getD_none]
        split
        · rw [mul_one]; exact hw
        · rw [mul_zero]; exact C.g.zero _
  · simp only [Matrix.of_apply,Far.pieces,Far.right]
    split
    · unfold Half.join
      cases finSumFinEquiv.symm j with
      | inl k => exact he _ (.inl ⟨k,_,rfl⟩)
      | inr k => change C.g.short _ (q * 0); rw [mul_zero]; exact C.g.zero _
    · unfold Half.join
      cases finSumFinEquiv.symm j with
      | inl k => change C.g.short _ (q * 0); rw [mul_zero]; exact C.g.zero _
      | inr k =>
        dsimp only [Sum.elim]
        split
        · rw [mul_one]; exact hw
        · rw [mul_zero]; exact C.g.zero _

theorem reserve (d : ℕ) (x : Far.Seed K n r) (h : Joint C.g (PartCells x.2.2) b) :
    Joint C.g (PivotBits.Wide.BaseCells (Far.reserved d x)) b := by
  obtain ⟨q,hq,hw,he⟩ := h
  refine ⟨q,hq,hw,?_⟩
  intro y hy
  cases hy with
  | x i j =>
    change C.g.short b (q * Panel.embed d 0 (x.2.2.1 i) j)
    simp only [Panel.embed,Nat.zero_le,ite_true,Nat.sub_zero]
    cases MM.inside (r+r) j.val with
    | some k => exact he _ (.inl ⟨i,k,rfl⟩)
    | none => change C.g.short _ (q * 0); rw [mul_zero]; exact C.g.zero _
  | y e j =>
    change C.g.short b (q * Panel.embed d 0 (x.2.2.2 e) j)
    simp only [Panel.embed,Nat.zero_le,ite_true,Nat.sub_zero]
    cases MM.inside (r+r) j.val with
    | some k => exact he _ (.inr ⟨e,k,rfl⟩)
    | none => change C.g.short _ (q * 0); rw [mul_zero]; exact C.g.zero _

end WLMI.ThreadBits.Seats
end
