import GMP.Time.Search.DepotInspect

/-!
# Four visits suffice, regardless of multiplicity or repeated owners
-/

namespace GMP.Search.Depot

open GMP.Cluster hiding Shape
open GMP.Cost hiding keep
open GMP.Queries.Digit
open GMP.Search.Geometry hiding Site

open Wire Wire.Piece Wire.Locker
open Atlas
open scoped Classical
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d t : ℕ} {g : Rates} {z z' : Rack} {w : Canopy.Plan} {k : TypeId} {y : Pattern}  {q : Ink} {x : Tickets} {y' : Batch}  {m : Canopy.Store} {b : Site} {idx : VEB.Index} {c f n : ℕ} {p l : Piece} {v : Mini.Kit} {r : Vectors.Array2} {L : List Piece} {u : Rows} {o : Parcel.Directory} {T : ℕ}

abbrev Scan := Active × ℕ × ℕ × ℕ × Four

def visit (z : ℕ × Scan) : Run Scan :=
  let a := z.2.2
  Cost.bind (Flight.selectRank ((false,0),a.2.2.2,z.1)) fun e =>
  Cost.bind (Cost.frame inspect (a,z.2.1,a.1,a.2.1,a.2.2.1,e)) fun y =>
  ret (y.2,y.1)

def prepare (z : Scan) : Run Active :=
  Cost.bind (Cost.loop 4 (fun i s => visit (i,s)) z) fun y => ret y.1

theorem visit_checked : Checked Bit visit := by
  certify_cost [Flight.selectRank_expr,inspect_checked]

theorem prepare_checked : Checked Bit prepare := by certify_cost [visit_checked]

theorem Cuts.join {x₀ x₁ x₂ : Tickets} {y₀ y₁ y₂ : Batch} {z₀ z₁ z₂ : Rack}
    (l : Cuts g c z₀ x₀ y₀ z₁ x₁ y₁) (h : Cuts g c z₁ x₁ y₁ z₂ x₂ y₂) :
    Cuts g c z₀ x₀ y₀ z₂ x₂ y₂ := by
  induction h with
  | nil => exact l
  | step m b _ v e w ih => exact ih.step m b v e w

def allClear (g : Rates) (z : Rack) (f : Four) (t : ℕ) :=
  ∀ j < t, Clear g z (item f j)

attribute [local irreducible] inspect
theorem prepare_steps (h : Ready g z v r) (a : z.okay c) {f : Four}
    (l : contained g.size f) (w : t ≤ 4) (x : Tickets) (y : Batch) :
    ∃ z' x' y' d, Cost.loop t (fun i s => visit (i,s))
      (z.state v r x y,g.size,g.threshold,c,f) =
        ((Rack.state z' v r x' y',g.size,g.threshold,c,f),d) ∧
      Cuts g c z x y z' x' y' ∧ Ready g z' v r ∧ z'.okay c ∧ allClear g z' f t ∧
      d+due g z' x' y' ≤ due g z x y+1+t*(125+151*VEB.layers g.size) := by
  induction t with
  | zero =>
    refine ⟨z,x,y,1,rfl,.nil,h,a,fun _ e => (Nat.not_lt_zero _ e).elim,by omega⟩
  | succ t ih =>
    obtain ⟨u,l',q,b,k,s,t',m,p,d⟩ := ih (Nat.le_of_succ_le w)
    obtain ⟨v',x',y',n,o,u',a',q',r',c'⟩ :=
      inspect_step (x:=l') (y':=q) .nil t' m (l t w)
    obtain ⟨e,c⟩ := Flight.selectRank_spec false 0 t f
    change _ = item f t at e
    refine ⟨v',x',y',b+((Flight.selectRank ((false,0),f,t)).2+(n+0+1)+1)+2,?_,
      s.join u',a',q',?_,?_⟩
    · rw [Cost.loop_succ,k]
      simp only [visit,Cost.bind,Cost.frame,ret,e,o]
    · intro j h
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with g|rfl
      · exact u'.clear (p _ g)
      exact r'
    rw [Nat.succ_mul]
    omega

theorem prepare_spec (h : Ready g z v r) (a : z.okay c) {f : Four}
    (l : contained g.size f) (x : Tickets) (y : Batch) :
    ∃ z' x' y' d, prepare (z.state v r x y,g.size,g.threshold,c,f) =
        (Rack.state z' v r x' y',d) ∧
      Cuts g c z x y z' x' y' ∧ Ready g z' v r ∧ z'.okay c ∧ allClear g z' f 4 ∧
      d+due g z' x' y' ≤ due g z x y+502+604*VEB.layers g.size := by
  obtain ⟨w,t,u,d,k,s,p,q,r',b⟩ := prepare_steps h a l le_rfl x y
  refine ⟨w,t,u,d+0+1,?_,s,p,q,r',by omega⟩
  simp only [prepare,Cost.bind,k,ret]

end GMP.Search.Depot

