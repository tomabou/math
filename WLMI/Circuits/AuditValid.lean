import WLMI.NumberHeight.Stacks
import WLMI.Circuits.AuditMatrix

/-! # Reconstructing the dense certificate of a layered matrix -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design.Auditor
open Weave Filter Function Finset
open scoped Classical
variable {X Y Z : Ty} {C D : Scope}

variable {H L : C.Aux}

open Matrix
abbrev Full (C : Scope) (H : C.Aux) := ∀ p x, 0 < H p x

variable {A : C.Mat H} {i : C.Aux}

def fill (pos : Full C H) (A : C.Mat H) : C.Data tableTy :=
  fun p x u v => A p x (addr (pos p x) u.val) (addr (pos p x) v.val)

theorem NatG.addr (pos : Full C H) (h : NatG C H) (hi : NatG C i) :
    NatG C (fun p x => (Design.addr (pos p x) (i p x)).val) := by
  refine (Gen.ite (hi.lt h) hi (NatG.const 0)).change fun p x => ?_
  unfold Design.addr
  split <;> rfl

theorem Seen.fill (a : Seen C H A) (pos : Full C H) (h : NatG C H) :
    Gen C tableTy (Auditor.fill pos A) := by
  let m : C.Aux := fun p _ => p.N
  let n : (C.each m).Aux := fun p _ => p.N
  let D := (C.each m).each n
  let G : D.Aux := fun p x => H p x.1.1
  have hg := Gen.each (Gen.each h m) n
  have p' : Full D G := fun p x => pos p x.1.1
  refine Gen.table (Gen.table ?_)
  exact ((a.each m).each n).get (C:=D) (H:=G)
    (i:=fun p x => Design.addr (p' p x) x.1.2.val) (j:=fun p x => Design.addr (p' p x) x.2.val)
    (NatG.addr p' hg (Gen.each (NatG.index m) n)) (NatG.addr p' hg (NatG.index n))

theorem addr_in {m n : ℕ} (h : 0 < m) (s : m ≤ n) (p : 0 < n) (i : Fin m) :
    addr h (addr p i.val).val = i := by
  simp [addr,i.isLt.trans_le s,i.isLt]

theorem Seen.unfill (pos : Full C H) (s : Fits C H)
    (a : Gen C tableTy (Auditor.fill pos A)) : Seen C H A := by
  apply Gen.congr (Seen.square a H)
  filter_upwards [s] with p h
  intro x
  change A p x.1.1 (addr _ (addr p.pos x.1.2.val).val) (addr _ (addr p.pos x.2.val).val) = _
  rw [addr_in _ (h _) _,addr_in _ (h _) _]

variable {P : C.Data (.tab tableTy)}

open NumberHeight.Square in
theorem universal :
    ∃ e : Expr NumberHeight.Square.Input tableTy,
      ColorHeight.Controlled e ∧ Implements e := by
  let D := Scope.id NumberHeight.Square.Input
  let f : D.Aux := fun p x => dim p.N x.1
  have hv := Gen.here D
  have g : NatG D f :=
    Gen.ite ((NatG.const 1).le hv.fst)
      (Gen.ite (NatG.le hv.fst NatG.size) hv.fst NatG.size) (NatG.const 1)
  have pg : Full D f := fun p _ => dim_pos p.pos _
  have sg : Fits D f := Eventually.of_forall fun p _ => dim_le p.pos _
  obtain ⟨e,ce,he⟩ :=
    (((Seen.square hv.snd.fst f).mul (Seen.square hv.snd.snd f) g sg).fill pg g)
  refine ⟨e,ce,?_⟩
  intro K _ _ N h s w d A B
  exact all he ⟨⟨Twin.world K,N,h⟩,s,w⟩ (d,A,B)

open NumberHeight.Square in
theorem recovered {K : Type} [Field K] [DecidableEq K] {N n : ℕ}
    (hn : 0 < n) (u : n ≤ N) (h : 0 < N) (A : Sq K n) (B : Tab K N N) :
    result h n (fun i j => A (addr hn i.val) (addr hn j.val)) B =
      fun i j => (A * Design.square n h B) (addr hn i.val) (addr hn j.val) := by
  have e : Design.square n h (fun i j => A (addr hn i.val) (addr hn j.val)) = A := by
    ext i j
    simp only [Design.square,of_apply,addr_in hn u h]
  suffices t : ∀ d (p : 0 < d), d = n →
      (fun i j : Fin N => (Design.square d h
        (fun i j => A (addr hn i.val) (addr hn j.val)) * Design.square d h B)
          (addr p i.val) (addr p j.val)) =
        fun i j => (A * Design.square n h B) (addr hn i.val) (addr hn j.val) from
    t _ (dim_pos h n) (dim_eq hn u)
  rintro _ p rfl
  rw [e]

theorem Seen.compose (h : NatG C H) (s : Fits C H) (pos : Full C H)
    (hl : NatG C L) (sl : Fits C L) (a : Gen C (.tab tableTy) P) :
    Seen C H (fun p x => Design.compose (plates (H p x) p.pos (P p x)) (L p x)) := by
  let W : ∀ p x, ℕ → Sq p.K (H p x) :=
    fun p x => Design.compose (plates (H p x) p.pos (P p x))
  let F : C.Trace tableTy := fun p x i u v =>
    W p x i (addr (pos p x) u.val) (addr (pos p x) v.val)
  apply Seen.unfill pos s
  refine Gen.linear F hl sl ((Seen.one C H).fill pos h) ?_
  obtain ⟨d,cd,hd⟩ := h
  obtain ⟨r,cr,hr⟩ := a
  obtain ⟨e,ce,he⟩ := universal
  refine ⟨NumberHeight.Square.step e d r,NumberHeight.Square.control ce cd cr,
    NumberHeight.Square.linear he d cr.tame,?_⟩
  filter_upwards [hd,hr,s] with p hd hr hs
  intro i
  change (NumberHeight.Square.step e d r).eval p.pos p.seed p.slots
    (C.val p i.1,i.2.val,F p i.1 i.2.val) = _
  rw [NumberHeight.Square.step_eval he]
  change NumberHeight.Square.result p.pos (d.atRun p (C.val p i.1)) (F p i.1 i.2.val)
    (r.atRun p (C.val p i.1) (addr p.pos i.2.val)) = _
  rw [hd,hr]
  exact recovered (pos p i.1) (hs _) p.pos (W p i.1 i.2.val) _

theorem sparse (h : NatG C H) (s : Fits C H) (hl : NatG C L) (sl : Fits C L)
    (a : Gen C (.tab tableTy) P) :
    Test C (fun p x => Affordable (H p x) p.pos (P p x) (L p x)) := by
  unfold Affordable
  refine Test.allFin hl sl ?_
  have f := Gen.cell (a.each L) (NatG.index L)
  exact ((Seen.square f (fun p x => H p x.1)).nz (Gen.each h L) (s.each L)).le (Gen.each h L)

end WLMI.Design.Auditor
end

/-! # Evaluating a single coefficient of the bilinear identity -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design.Auditor
open Weave Filter Function Finset
open scoped Classical
variable {X Y Z : Ty} {C D : Scope}

variable {H L : C.Aux}

variable {A B F : C.Mat H} {x y z : C.Aux}
abbrev Scope.Pos (C : Scope) (m : C.Aux) := ∀ p w, Fin (m p w)
abbrev Index (C : Scope) {m : C.Aux} (i : C.Pos m) := NatG C (fun p w => (i p w).val)

variable {i u : C.Pos x} {j v : C.Pos y} {k w : C.Pos z}

theorem KG.eq {a b : C.Data .field} (h : KG C a) (g : KG C b) :
    Test C (fun p r => a p r = b p r) :=
  (h.sub g).test.change fun _ _ => sub_eq_zero

theorem KG.delta (hi : Index C i) (hu : Index C u) :
    KG C (fun p r => Weave.delta (i p r) (u p r)) :=
  Gen.classicalIf ((NatG.eq hi hu).change fun _ _ => Fin.ext_iff.symm) KG.one KG.zero

theorem position (e : ∀ p r, x p r*y p r ≤ H p r)
    (hi : Index C i) (hj : Index C j) (hy : NatG C y) :
    Index C (m:=H) (fun p r => insidePair (e p r) (i p r) (j p r)) :=
  NatG.add hj (hy.mul hi)

theorem column {r : C.Pos H} (ha : Seen C H A) (hr : Index C r) :
    KG (C.each H) (fun p w => A p w.1 w.2 (r p w.1)) :=
  (ha.each H).get (C:=C.each H) (H:=fun p w => H p w.1)
    (i:=fun _ w => w.2) (j:=fun p w => r p w.1) (NatG.index H) (Gen.each hr H)

theorem checkEntry (h : NatG C H) (hs : Fits C H) (hy : NatG C y) (hz : NatG C z)
    (ha : Seen C H A) (hb : Seen C H B) (hf : Seen C H F)
    (ex : ∀ p r, x p r*y p r ≤ H p r) (ey : ∀ p r, y p r*z p r ≤ H p r)
    (ez : ∀ p r, x p r*z p r ≤ H p r)
    (hi : Index C i) (hj : Index C j) (hv : Index C v) (hk : Index C k)
    (hu : Index C u) (hw : Index C w) :
    Test C fun p r =>
      (∑ s, A p r s (insidePair (ex p r) (i p r) (j p r)) *
        B p r s (insidePair (ey p r) (v p r) (k p r)) *
        F p r s (insidePair (ez p r) (u p r) (w p r))) =
        delta (j p r) (v p r) * delta (i p r) (u p r) * delta (k p r) (w p r) :=
  KG.eq (KG.sumFin h hs (KG.mul (KG.mul
    (column ha (position ex hi hj hy)) (column hb (position ey hv hk hz)))
    (column hf (position ez hu hw hz))))
    (KG.mul (KG.mul (KG.delta hj hv) (KG.delta hi hu)) (KG.delta hk hw))

end WLMI.Design.Auditor
end

/-! # Exhaustive coefficient verification on the small dimensions -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design.Auditor
open Weave Filter Function Finset
open scoped Classical
variable {X Y Z : Ty} {C D : Scope}

variable {H L : C.Aux}

variable {A B F : C.Mat H} {x y z : C.Aux}

theorem checkProduct (h : NatG C H) (hs : Fits C H)
    (hx : NatG C x) (hy : NatG C y) (hz : NatG C z)
    (sx : Fits C x) (sy : Fits C y) (sz : Fits C z)
    (ha : Seen C H A) (hb : Seen C H B) (hf : Seen C H F)
    (ex : ∀ p r, x p r*y p r ≤ H p r) (ey : ∀ p r, y p r*z p r ≤ H p r)
    (ez : ∀ p r, x p r*z p r ≤ H p r) :
    Test C (fun p r => IsProduct (ex p r) (ey p r) (ez p r) (A p r) (B p r) (F p r)) := by
  unfold IsProduct
  apply Test.allFin hx (sx)
  apply Test.allFin (Gen.each hy _) (sy.each _)
  apply Test.allFin (Gen.each (Gen.each hy _) _) ((sy.each _).each _)
  apply Test.allFin (Gen.each (Gen.each (Gen.each hz _) _) _) (((sz.each _).each _).each _)
  apply Test.allFin (Gen.each (Gen.each (Gen.each (Gen.each hx _) _) _) _) ((((sx.each _).each _).each _).each _)
  apply Test.allFin (Gen.each (Gen.each (Gen.each (Gen.each (Gen.each hz _) _) _) _) _) (((((sz.each _).each _).each _).each _).each _)
  let E := ((((((C.each (fun p r => x p r)).each (fun p r => y p r.1)).each (fun p r => y p r.1.1)).each (fun p r => z p r.1.1.1)).each (fun p r => x p r.1.1.1.1)).each (fun p r => z p r.1.1.1.1.1))
  apply checkEntry (C:=E)
    (H:=fun p r => H p r.1.1.1.1.1.1)
    (x:=fun p r => x p r.1.1.1.1.1.1)
    (y:=fun p r => y p r.1.1.1.1.1.1)
    (z:=fun p r => z p r.1.1.1.1.1.1)
    (i:=fun _ r => r.1.1.1.1.1.2)
    (j:=fun _ r => r.1.1.1.1.2)
    (v:=fun _ r => r.1.1.1.2)
    (k:=fun _ r => r.1.1.2)
    (u:=fun _ r => r.1.2)
    (w:=fun _ r => r.2)
    (Gen.each (Gen.each (Gen.each (Gen.each (Gen.each (Gen.each h _) _) _) _) _) _) ((((((hs.each _).each _).each _).each _).each _).each _)
    (Gen.each (Gen.each (Gen.each (Gen.each (Gen.each (Gen.each hy _) _) _) _) _) _) (Gen.each (Gen.each (Gen.each (Gen.each (Gen.each (Gen.each hz _) _) _) _) _) _)
    ((((((ha.each _).each _).each _).each _).each _).each _) ((((((hb.each _).each _).each _).each _).each _).each _) ((((((hf.each _).each _).each _).each _).each _).each _)
    (fun _ _ => ex _ _) (fun _ _ => ey _ _) (fun _ _ => ez _ _)
  · exact (Gen.each (Gen.each (Gen.each (Gen.each (Gen.each (NatG.index _) _) _) _) _) _)
  · exact (Gen.each (Gen.each (Gen.each (Gen.each (NatG.index _) _) _) _) _)
  · exact (Gen.each (Gen.each (Gen.each (NatG.index _) _) _) _)
  · exact (Gen.each (Gen.each (NatG.index _) _) _)
  · exact (Gen.each (NatG.index _) _)
  · exact (NatG.index _)

end WLMI.Design.Auditor
end

/-! # The verifier reads only the settings and the candidate tables -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design.Auditor
open Weave Filter Function Finset
open scoped Classical
variable {X Y Z : Ty} {C D : Scope}

variable {H L : C.Aux}

theorem Test.guard {P : ∀ p, C.D p → Prop} {Q : ∀ p r, P p r → Prop}
    (h : Test C P) (g : Test (C.sub P) (fun p x => Q p x.val x.property)) :
    Test C (fun p x => ∃ h, Q p x h) := by
  apply Test.split h
  · refine g.change fun p x => ⟨fun g => ⟨x.property,g⟩,?_⟩
    rintro ⟨_,e⟩
    exact e
  · exact Test.dec BitG.no fun _ x => by
      simp [show ¬ P _ _ from x.property]

variable {l : C.Data settings} {q : C.Data recipe}

theorem geometry (hl : Gen C settings l) (hq : Gen C recipe q) :
    Test C (fun p x => FitsBox (q p x).1.1 (q p x).1.2.1 (q p x).1.2.2 p.N (l p x)) := by
  have hx : NatG C (fun p x => (q p x).1.1) := hq.fst.fst
  have hy : NatG C (fun p x => (q p x).1.2.1) := hq.fst.snd.fst
  have hh : NatG C (fun p x => (q p x).1.2.2) := hq.fst.snd.snd
  have hz : NatG C (fun p x => (l p x).2.2.1) := hl.snd.snd.fst
  unfold FitsBox
  exact Test.and ((NatG.const 1).le hz) (Test.and (hz.le hx) (Test.and (hz.le hy)
    (Test.and (hx.le hl.fst) (Test.and (hy.le hl.snd.fst)
    (Test.and ((hx.mul hy).le hh) (Test.and ((hy.mul hz).le hh) (Test.and ((hx.mul hz).le hh)
    (Test.and (hh.le (NatG.mul hl.snd.snd.snd.snd (hx.mul hy))) (Test.and (hh.le NatG.size)
      (NatG.le hl.snd.snd.snd.fst NatG.size))))))))))

theorem verify (hl : Gen C settings l) (hq : Gen C recipe q) :
    Test C (fun p x => Design.Valid p.pos (l p x) (q p x)) := by
  unfold Design.Valid
  have fg := geometry hl hq
  apply Test.guard fg
  let P := fun p x => FitsBox (q p x).1.1 (q p x).1.2.1 (q p x).1.2.2 p.N (l p x)
  let D := C.sub P
  have g := hq.sub P
  have u := hl.sub P
  let x : D.Aux := fun p i => (q p i.val).1.1
  let y : D.Aux := fun p i => (q p i.val).1.2.1
  let H : D.Aux := fun p i => (q p i.val).1.2.2
  let z : D.Aux := fun p i => (l p i.val).2.2.1
  let L : D.Aux := fun p i => (l p i.val).2.2.2.1
  have hx : NatG D x := g.fst.fst
  have hy : NatG D y := g.fst.snd.fst
  have hz : NatG D z := u.snd.snd.fst
  have hh : NatG D H := g.fst.snd.snd
  have ht : NatG D L := u.snd.snd.snd.fst
  have ar (p) (i : D.D p) : 0 < H p i ∧ H p i ≤ p.N ∧ L p i ≤ p.N ∧
      x p i ≤ p.N ∧ y p i ≤ p.N ∧ z p i ≤ p.N := by
    obtain ⟨a,b,c,_,_,f,_,_,_,d,e⟩ := i.property
    have x₁ := Nat.le_mul_of_pos_right (x p i) (a.trans c)
    have y₁ := Nat.le_mul_of_pos_left (y p i) (a.trans b)
    have g := (Nat.mul_pos (a.trans b) (a.trans c)).trans_le f
    exact ⟨g,d,e,(x₁.trans f).trans d,(y₁.trans f).trans d,b.trans ((x₁.trans f).trans d)⟩
  have sh : Fits D H := Eventually.of_forall fun p i => (ar p i).2.1
  have sl : Fits D L := Eventually.of_forall fun p i => (ar p i).2.2.1
  apply Test.and (sparse hh sh ht sl g.snd.fst)
  exact checkProduct hh sh hx hy hz
    (Eventually.of_forall fun p i => (ar p i).2.2.2.1)
    (Eventually.of_forall fun p i => (ar p i).2.2.2.2.1)
    (Eventually.of_forall fun p i => (ar p i).2.2.2.2.2)
    (Seen.compose hh sh (fun p i => (ar p i).1) ht sl g.snd.fst)
    (Seen.square g.snd.snd.fst H) (Seen.square g.snd.snd.snd H)
    (fun _ i => i.property.2.2.2.2.2.1)
    (fun _ i => i.property.2.2.2.2.2.2.1)
    (fun _ i => i.property.2.2.2.2.2.2.2.1)

theorem code :
    ∃ test : Expr (settings ⊗ₜ recipe) .bit, ColorHeight.Controlled test ∧ Certifies test (fun p => Design.Valid (K:=p.K) p.pos) := by
  have h := Gen.here (.id (settings ⊗ₜ recipe))
  obtain ⟨test,ct,f⟩ := verify h.fst h.snd
  refine ⟨test,ct,fun p s w x y => ?_⟩
  have e := all f ⟨p,s,w⟩ (x,y)
  exact (iff_of_eq (congrArg (fun b : Bool => b = true) e)).trans decide_eq_true_iff

end WLMI.Design.Auditor
end
