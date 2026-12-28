import GMP.Time.Search.MiniBorder

/-!
# Maintaining all pairwise strict inequalities between two lists
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

abbrev Feed := (Kit × Meter) × ℕ × ℕ × ℕ

def zeroMeter (_ : Unit) : Run Meter :=
  Cost.bind (initial ()) fun a =>
  Cost.bind (Cost.frame initial (a,())) fun b => ret (b,0)

def feed (z : Feed) : Run (Kit × Meter) :=
  let t := z.1.1
  let b := z.1.2
  let h := z.2.1
  let x := z.2.2.1
  let y := z.2.2.2
  Cost.bind (Cost.size b.1.1.2) fun n =>
  Cost.bind (Cost.add x 1) fun u =>
  Cost.bind (Cost.frame measure
    ((b.1.2,b.2,n,h,x,y,u),(t,b.1.1),h,x,y,n)) fun l =>
  let w := l.1
  Cost.bind (Cost.frame measure
    ((l.2.1.2,w.2.1,l.2.2,w.2.2.1,w.2.2.2.2.1,w.2.2.2.2.2.1),
      (l.2.1.1,w.1),w.2.2.2.1,w.2.2.2.2.2.1,w.2.2.2.2.2.2,w.2.2.1)) fun r =>
  let q := r.1
  Cost.bind (stitch (r.2.1.1,q.2.1,q.2.2.1,r.2.2,q.2.2.2)) fun m =>
  ret (r.2.1.1,(q.1,r.2.1.2),m)

theorem meter_cell : Cell Bit Meter := .pair (.pair book_cell book_cell) (.scalar .index)
theorem zeroMeter_checked : Checked Bit zeroMeter := by
  have q : Checked Bit (fun a : Book => Cost.frame initial (a,())) :=
    .input (.save .unit (.lit .unit ())) (.frame initial_checked)
  exact .pipe initial_checked (.pipe q (.value (.save .index (.lit .index 0))))
theorem feed_checked : Checked Bit feed := by certify_cost [measure_checked,stitch_expr]

theorem zeroMeter_spec {k : ℕ} (hk : 0 < k) (v w : Values) :
    Measured k 0 v w (zeroMeter ()).1 ∧ (zeroMeter ()).2 = 6 :=
  ⟨⟨⟨_,(initial_spec hk v).1⟩,⟨_,(initial_spec hk w).1⟩,
     (Represents.zero _).congr (by simp [compareR])⟩,rfl⟩

variable {v w : Values} {n k h : ℕ} {b : Meter} {t : Kit}

theorem feed_spec (g : Kit.Valid k t) (m : Measured k n v w b)
    (bound : k ≤ 2^h) (space : n+1 < k) (x y : ℕ) :
    ∃ c d, feed ((t,b),h,x,y) = ((t,c),d) ∧
      Measured k (n+1) (append v n x) (append w n y) c ∧ d ≤ 460+176*h := by
  obtain ⟨_,f⟩ := m.left
  obtain ⟨_,q⟩ := m.right
  obtain ⟨a,u,d,e,l,u',pa⟩ := measure_spec g f bound space x y
  obtain ⟨b',z,d',e',r,z',pb⟩ := measure_spec g q bound space y (x+1)
  have meet := g.stitch f.room m.matrix u' z'
  refine ⟨((a,b'),_),1+(1+(d+(d'+(65+0+1)+1)+1)+1)+1,?_,⟨l,r,meet⟩,by omega⟩
  simp only [feed,Cost.bind,Cost.frame,Cost.size,f.count,Cost.add,e,e',stitch_cost,ret]

end GMP.Search.Mini

