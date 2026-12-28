import GMP.Near.Geo.Carry

/-!
# Appending a tag and its coordinates

Both arrays grow via appendCell. Every coordinate is copied
individually. The bounds also hold at dimension zero.
-/

namespace GMP.Near.Geo

open GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Queries.Digit GMP.Reduction.ArrayCode

abbrev Point := Tag × Array ℕ
def get (a : Array ℕ) (i : ℕ) := a[i]?.getD 0

namespace Append

def tick (i : ℕ) (a b : Array ℕ) :=
  Cost.bind (Cost.read a i 0) fun t => appendCell (b,t)

def run (x : Point × Data) :=
  Cost.bind (loop x.2.1.k (fun i => tick i x.1.2) x.2.2.1) fun a =>
    keep (x.2.1,a) (appendCell (x.2.2.2,x.1.1))

def next (x : Point × Data) : Run Data :=
  let r := run x
  ((r.1.1.1,r.1.1.2,r.1.2),r.2)

theorem checkedTick : Checked Bit (fun v : ℕ × (Point × Dim) × Array ℕ =>
    keep v.2.1 (tick v.1 v.2.1.1.2 v.2.2)) := by
  have a : Expr Bit (fun v : ℕ × (Point × Dim) × Array ℕ => Cost.read v.2.1.1.2 v.1 0) := by
    certify_cost
  have p : Move Bit (fun v : (ℕ × (Point × Dim) × Array ℕ) × ℕ =>
      (v.1.2.1,v.1.2.2,v.2)) := by certify_cost
  exact letKeep a (.input p (.frame (.appendCell (.scalar .index))))

theorem checked : Checked Bit (fun x => keep x.1 (next x)) := by
  have walk := checkedLoop (n := fun z : Point × Dim => z.2.k)
    (body := fun i z => tick i z.1.2) (.fst (.snd .arg)) checkedTick
  have pre : Move Bit (fun z : Point × Data => (z.2.2.2,(z.1,z.2.1),z.2.2.1)) := by
    certify_cost
  have post : Move Bit (fun z : Array Tag × (Point × Dim) × Array ℕ =>
      ((z.2.1.1,z.2.1.2,z.2.2),z.1,z.2.1.1.1)) := by certify_cost
  have push : Checked Bit (appendCell (Y := Tag)) :=
    .appendCell (.scalar (.pair .index (.pair .index (.pair .index .index))))
  exact .output (.pipe (.input pre (.frame walk)) (.input post (.frame push)))
    (.comp .assoc (.split .arg .assoc))

theorem spec (n : ℕ) (a b : Array ℕ) :
    let z := loop n (fun i => tick i a) b
    z.1.size = b.size+n ∧ z.2 ≤ 1+8*n ∧
      ∀ j < b.size+n, get z.1 j = if j < b.size then get b j else get a (j-b.size) := by
  induction n with
  | zero =>
    simp only [loop_zero,Nat.add_zero,Nat.mul_zero]
    exact ⟨trivial,le_rfl,fun _ hj => (ite_eq_left hj).symm⟩
  | succ n ih =>
    obtain ⟨sz,cost,old⟩ := ih
    simp only [loop_succ,tick,Cost.bind,Cost.read,appendCell,Array.size_push,sz]
    refine ⟨rfl,by omega,?_⟩
    intro j hj
    rcases (show j ≤ b.size+n by omega).eq_or_lt with rfl|lt
    · rw [ite_eq_right (show ¬ b.size+n < b.size by omega),Nat.add_sub_cancel_left,← sz]
      simp [get]
    simpa only [get,Array.getElem?_push_lt (lt.trans_eq sz.symm),
      Array.getElem?_eq_getElem (lt.trans_eq sz.symm)] using old j lt

end Append
end GMP.Near.Geo

namespace GMP.Near.Geo

open GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Queries.Digit GMP.Reduction.ArrayCode

structure Prior (d e : Data) : Prop where
  same : e.1 = d.1
  coords : ∀ i < d.1.k, ∀ j < size d, coord e i j = coord d i j
  tags : ∀ j < size d, tag e j = tag d j

structure Extension (d : Data) (x : Point) (e : Data) : Prop extends Prior d e, Good e where
  num : size e = size d+1
  item : tag e (size d) = x.1
  value : ∀ i < d.1.k, coord e i (size d) = get x.2 i

variable {d e : Data} {p : Sparse} {x : Point} {u : Block}

theorem append_spec (good : Good d) (room : size d < d.1.space) (x : Point) :
    let r := Append.next (x,d)
    Extension d x r.1 ∧ r.2 ≤ 8*d.1.k+6 := by
  obtain ⟨sz,cost,h⟩ := Append.spec d.1.k x.2 d.2.1
  have count : (d.2.2.push x.1).size = size d + 1 := Array.size_push _
  refine ⟨⟨⟨rfl,?_,?_⟩,?_,?_,?_,?_⟩,?_⟩
  · intro i hi j hj
    have b : j*d.1.k+i < d.2.1.size := (Guide.code_lt hi hj).trans_eq good.length.symm
    exact (h _ (b.trans_le (Nat.le_add_right _ _))).trans (ite_eq_left b)
  · intro j hj
    change (d.2.2.push x.1)[j]?.getD (0,0,0,0) = _
    simp only [tag,Array.getElem?_push_lt hj,Array.getElem?_eq_getElem hj]
  · refine ⟨good.toExact,?_,?_⟩
    · exact count.le.trans room
    change (loop d.1.k (fun i => Append.tick i x.2) d.2.1).1.size =
      (d.2.2.push x.1).size*d.1.k
    rw [sz,count,Nat.succ_mul,good.length]
  · exact count
  · change (d.2.2.push x.1)[d.2.2.size]?.getD (0,0,0,0) = x.1
    simp
  · intro i hi
    have b := h (d.2.1.size+i) (Nat.add_lt_add_left hi _)
    rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),Nat.add_sub_cancel_left,
      good.length] at b
    exact b
  change (loop d.1.k (fun i => Append.tick i x.2) d.2.1).2+4+1 ≤ _
  omega

theorem Prior.place (a : Prior d e) (c : Block.complete d.1.h (size d) u)
    {i j : ℕ} (hi : i < d.1.k) (hj : u.member j) :
    u.place (coord e i) j = u.place (coord d i) j :=
  Block.place_congr (fun t ht => a.coords i hi t (Block.covered c ht)) hj

theorem Extension.stage (a : Extension d x e) (b : Indexed (d,p) (size d)) : Stage e (size d) 0 p := by
  refine ⟨a.toGood,a.num,b.capacity.trans (congrArg Dim.slots a.same.symm),?_⟩
  intro u done i hi j hj
  have c := Block.built_first.mp done
  change i < e.1.k at hi
  rw [a.same] at hi c
  change read (p,e.1.index u.1 i (u.slot (u.place (coord e i) j))) = j
  rw [a.toPrior.place c hi hj,a.same]
  exact b.complete u c i hi j hj

end GMP.Near.Geo

/-!
# Appending one item and indexing every new block
-/

namespace GMP.Near.Geo

open GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Queries.Digit GMP.Reduction.ArrayCode

def evolve (v : Point × Sorted) :=
  Cost.bind (Append.next (v.1,v.2.1)) fun e => keep e (sort (e,v.2.2))

theorem checkedEvolve : Checked Bit (fun z => keep z.1 (evolve z)) := by
  have pre : Move Bit (fun v : Point × Sorted => (v.2.2,v.1,v.2.1)) := by certify_cost
  have post : Move Bit (fun v : Sparse × Point × Data => (v.2.1,v.2.2,v.1)) := by certify_cost
  exact .pipe (.output (.input pre (.frame Append.checked)) post) (.frame checkedSort)

theorem evolve_spec : ∃ B, Poly Dim.work B ∧
    ∀ x z, Indexed z (size z.1) → size z.1 < z.1.1.space → let r := evolve (x,z)
    Extension z.1 x r.1.1 ∧ Indexed r.1 (size r.1.1) ∧
    r.2 ≤ B z.1.1*(fresh (size z.1) (z.1.1.h+1)+1) := by
  obtain ⟨T,⟨c,d,price⟩,ok⟩ := sort_spec
  let k v := c*(Dim.work v+1)^d
  have pk : Poly Dim.work k := ⟨c,d,fun _ => le_rfl⟩
  refine ⟨_,(pk.add ((Poly.param Dim.work).times 8)).plus 7,?_⟩
  rintro x ⟨z,p⟩ indexed room
  obtain ⟨a,b⟩ := append_spec indexed.toGood room x
  let e := (Append.next (x,z)).1
  obtain ⟨v,cost⟩ := ok e (size z) p (a.stage indexed)
  simp only [evolve,Cost.bind,keep]
  refine ⟨a,v,?_⟩
  change Extension z x e at a
  have upper : T e ≤ k z.1 := by
    unfold k
    rw [← a.same]
    exact price e
  rw [a.same] at cost
  let u := fresh (size z) (z.1.h+1)
  have add := Nat.mul_le_mul_right (u+1) upper
  have more := Nat.mul_le_mul_right u (show k z.1 ≤ k z.1+z.1.work*8+7 by omega)
  rw [Nat.mul_succ,Nat.mul_succ] at add
  change (Append.next (x,z)).2 + (sort (e,p)).2 + 1 ≤ (k z.1+z.1.work*8+7)*(u+1)
  change (Append.next (x,z)).2 ≤ 8*z.1.k+6 at b
  change (sort (e,p)).2 ≤ T e*(u+1) at cost
  have low : z.1.k ≤ z.1.work := by unfold Dim.work; omega
  rw [Nat.mul_succ] at cost ⊢
  omega

end GMP.Near.Geo
