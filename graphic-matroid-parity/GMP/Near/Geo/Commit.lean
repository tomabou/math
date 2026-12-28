import GMP.Near.Geo.Archive

/-!
# Registering a new completed block

Visit every product of levels for every point of the block.
Each registration consists of exactly two sparse writes. The
binary searches for the row use the completed permutation.
-/

namespace GMP.Near.Geo.Publish

open GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Queries.Digit GMP.Reduction.ArrayCode

abbrev Job := Sorted × Block
abbrev Index := Job × ℕ
abbrev Call := Index × Sparse

def scale (v : Index) := weightOf v.1
def depth (x : Job) := if x.2.1 ≤ x.1.1.1.h then x.2.1 else x.1.1.1.h
def amount (x : Job) := 2^depth x*x.1.1.1.lists

def lengthCode : Code weightOf (fun x : Job => 2^depth x) :=
  heightOf (p := depth) (by fixed_formula) (by
    intro x
    unfold depth scaleOf
    split <;> omega)

def amountCode : Code weightOf amount :=
  lengthCode.mul (Code.fixed _ (by fixed_formula))

def locate (x : Index × ℕ) :=
  let l := x.1.1.1.1.1.lists
  (x.1.2%l,x.1.1.2.2*x.2+x.1.2/l)

def args (v : Index) := locate (v,2^depth v.1)
def box (v : Index) := Product.address (v.1.1,v.1.2,args v)
def result (z : Index × (ℕ × ℕ) × ℕ) :=
  (z.1.1.1.1.1.row z.1.1.2 z.2.1.1 z.2.2,z.2.1.2)
def name (v : Index) := result (v,args v,box v)

def argsCode : Code scale args :=
  (lengthCode.left ℕ).after (g := locate) (by fixed_formula)

def boxCode : Code scale box := by
  have pre : Move Bit (fun v : Index × ℕ × ℕ => (v.1.2,v.1.1.1,v.1.1.2,v.2)) := by
    certify_cost
  have post : Move Bit (fun v : ℕ × Product.Job ℕ => (((v.2.1,v.2.2.1),v.1),v.2.2.2)) := by
    certify_cost
  exact argsCode.bind (focus Product.addressCode pre post (fun _ => rfl) (fun _ => le_rfl))

def nameCode : Code scale name :=
  (argsCode.both boxCode).after (g := result) (by fixed_formula)

def prev (v : Call × ℕ × ℕ) :=
  let base := v.2.1*(v.1.1.1.1.1.1.space+1)
  let ptr := read (v.1.2,base)
  (base+(v.2.2+1),ptr)

def mark (v : Call × ℕ × ℕ) :=
  (v.2.1*(v.1.1.1.1.1.1.space+1)+0,v.2.2+1)

def change (v : Call) := Book.insert v.1.1.1.1.1 (name v.1).1 (name v.1).2 v.2

def changeEdit : Edit scale change := by
  let x := (nameCode.left Sparse).after (g := prev) (by fixed_formula [readFormula])
  let y := (nameCode.left Sparse).after (g := mark) (by fixed_formula)
  refine ((Edit.write x).pipe (Edit.write y)).cast ?_
  intro z
  simp only [change,Book.insert,prev,mark,Dim.cell,Nat.add_zero]

def run := Edit.acted amountCode changeEdit

theorem checked : Checked Bit (fun v => keep v.1 (run v)) :=
  Edit.checkedActed amountCode changeEdit

theorem run_eq (v : Job × Sparse) :
    (run v).1 = sweep (fun j p => change ((v.1,j),p)) v.2 (amount v.1) :=
  Edit.acted_eq amountCode changeEdit v

theorem time : ∃ c d, ∀ v, (run v).2 ≤ c*(weightOf v.1+1)^d*(amount v.1+1) := by
  obtain ⟨_,⟨c,d,b⟩,t⟩ := Edit.acted_price amountCode changeEdit
  exact ⟨c,d,fun v => (t v).trans (Nat.mul_le_mul_right _ (b _))⟩

end GMP.Near.Geo.Publish

namespace GMP.Near.Geo.Publish

open GMP.Cost GMP.Near.Micro

def idOf (d : Data) (u : Block) (j t : ℕ) := (j-u.start)*d.1.lists+t

def state (d : Data) (n h : ℕ) (u : Block) (a : ℕ) : Registered := fun v j t =>
  begun d n h v j t ∨ (v = u ∧ Available d u j t ∧ idOf d u j t < a)

variable {d : Data} {z : Sorted} {p : Sparse} {L : Book} {u : Block}
  {n h i a j t l b : ℕ} {V : Live}

theorem id_lt (x : Available d u j t) : idOf d u j t < u.length*d.1.lists :=
  Guide.code_lt x.test (Block.index x.inside).1

theorem id_eq (x : Available d u j t) (y : Available d u l b)
    (eq : idOf d u j t = idOf d u l b) : j = l ∧ t = b := by
  have top := congrArg (· / d.1.lists) eq
  have bot := congrArg (· % d.1.lists) eq
  simp only [idOf,Guide.code_div _ x.test,Guide.code_div _ y.test] at top
  simp only [idOf,Guide.code_mod _ x.test,Guide.code_mod _ y.test] at bot
  exact ⟨(Block.index x.inside).2.symm.trans
    ((congrArg u.slot top).trans (Block.index y.inside).2),bot⟩

theorem id_all (cu : Block.complete d.1.h (size d) u) (ha : a < u.length*d.1.lists) :
    ∃ j t, Available d u j t ∧ idOf d u j t = a := by
  have pos : 0 < d.1.lists := Nat.pos_of_ne_zero (fun eq => by simp [eq] at ha)
  have lt : a/d.1.lists < u.length := (Nat.div_lt_iff_lt_mul pos).mpr ha
  refine ⟨_,_,⟨cu,Block.slot_mem lt,Nat.mod_lt a pos⟩,?_⟩
  rw [idOf,Block.slot,Nat.add_sub_cancel_left,Nat.mul_comm,Nat.div_add_mod]

theorem next (x : Available d u j t) (eq : idOf d u j t = a) (v : Block) (l b : ℕ) :
    state d n h u (a+1) v l b ↔
      state d n h u a v l b ∨ v = u ∧ l = j ∧ b = t := by
  unfold state
  constructor
  · rintro (old|⟨rfl,y,lt⟩)
    · exact Or.inl (Or.inl old)
    rcases (Nat.le_of_lt_succ lt).eq_or_lt with yes|before
    · exact Or.inr ⟨rfl,id_eq y x (yes.trans eq.symm)⟩
    exact Or.inl (Or.inr ⟨rfl,y,before⟩)
  rintro ((old|⟨rfl,y,lt⟩)|⟨rfl,rfl,rfl⟩)
  · exact Or.inl old
  · exact Or.inr ⟨rfl,y,Nat.lt_succ_of_lt lt⟩
  exact Or.inr ⟨rfl,x,Nat.lt_succ_of_le eq.le⟩

theorem start (x : Archive d (begun d n h) V p L) (u : Block) :
    Archive d (state d n h u 0) V p L := by
  apply x.congr
  intro r i b _
  simp [state]

theorem finish (x : Archive d (state d n h u (u.length*d.1.lists)) V p L)
    (low : h ≤ d.1.h) (fire : Block.fire n h) (eq : u = Block.recent (n+1) h) :
    Archive d (begun d n (h+1)) V p L := by
  refine x.congr ?_
  intro r i b c
  rw [state,begun,begun,Block.stage low]
  refine or_congr Iff.rfl ?_
  constructor
  · exact fun y => ⟨fire,y.1.trans eq⟩
  rintro ⟨_,e⟩
  have yes : r = u := e.trans eq.symm
  subst yes
  exact ⟨rfl,c,id_lt c⟩

end GMP.Near.Geo.Publish

namespace GMP.Near.Geo.Publish

open GMP.Cost GMP.Near.Micro

variable {d : Data} {z : Sorted} {p : Sparse} {L : Book} {u : Block}
  {n h a j t r : ℕ} {V : Live}

theorem amount_eq (f : Fresh z.1 n h u) :
    amount (z,u) = u.length*z.1.1.lists := by
  simp only [amount,depth,ite_eq_left f.done.1,Block.length]

theorem args_eq (x : Available z.1 u j t) :
    args ((z,u),idOf z.1 u j t) = (t,j) := by
  simp only [args,locate,idOf,depth,ite_eq_left x.done.1,Guide.code_div _ x.test,
    Guide.code_mod _ x.test]
  exact Prod.ext rfl (Block.index x.inside).2

theorem name_eq (x : Available z.1 u j t) (lu : Listed z u) :
    name ((z,u),idOf z.1 u j t) = (rowOf z.1 u j t,j) := by
  simp only [name,result,box,args_eq x,Product.address_eq lu x.done.1,rowOf]

def Progress (d : Data) (V : Live) (n h : ℕ) (u : Block) (r a : ℕ) (p : Sparse) :=
  ∃ L, Archive d (state d n h u a) V p L ∧ Book.volume d.1 L = r+a

theorem advance (f : Fresh z.1 n h u) (lu : Listed z u)
    (ha : a < u.length*z.1.1.lists) (valid : Progress z.1 V n h u r a p) :
    Progress z.1 V n h u r (a+1) (change (((z,u),a),p)) := by
  obtain ⟨L,b,count⟩ := valid
  obtain ⟨j,t,x,e⟩ := id_all (d := z.1) f.done ha
  have new : ¬ state z.1 n h u a u j t := by
    rintro (old|⟨_,_,lt⟩)
    · exact f.free old
    exact (Nat.lt_irrefl _ (e ▸ lt))
  have eq := name_eq x lu
  rw [e] at eq
  simp only [change,eq]
  refine ⟨_,b.push x new (next x e),?_⟩
  rw [Book.push_cost (x.row b.toGood),count,Nat.add_assoc]

theorem publish (f : Fresh z.1 n h u) (lu : Listed z u)
    (valid : Archive z.1 (begun z.1 n h) V p L) (low : h ≤ z.1.1.h)
    (fire : Block.fire n h) (eq : u = Block.recent (n+1) h) :
    ∃ M, Archive z.1 (begun z.1 n (h+1)) V (run ((z,u),p)).1 M ∧
      Book.volume z.1.1 M = Book.volume z.1.1 L + u.length*z.1.1.lists := by
  let r := Book.volume z.1.1 L
  have first : Progress z.1 V n h u r 0 p := ⟨L,start valid u,rfl⟩
  have final := sweep_spec (g := fun a q => change (((z,u),a),q))
    (n := u.length*z.1.1.lists) (Progress z.1 V n h u r) first
    (fun _ lt _ prev => advance f lu lt prev)
  obtain ⟨M,m,b⟩ := final
  simp only [run_eq,amount_eq f]
  exact ⟨M,finish m low fire eq,b⟩

end GMP.Near.Geo.Publish

/-!
# Executing all product registrations of an insertion

The number of additional list entries is exact. It equals the
total size of the new blocks times the number of level tuples.
-/

namespace GMP.Near.Geo

open GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Queries.Digit GMP.Reduction.ArrayCode

def sortedInfo : Formula Bit (Carry.headOf (Prod.fst : Sorted → Data)) :=
  Formula.focus (h := (Prod.fst : Sorted → Data)) (f := Carry.headOf id) (.fst .arg) dataInfo

def commit := Carry.process Publish.run sortedInfo

theorem checkedCommit : Checked Bit (fun z => keep z.1 (commit z)) :=
  Carry.checked Publish.run sortedInfo Publish.checked

namespace Publish

def Pass (d : Data) (V : Live) (n v h : ℕ) (p : Sparse) :=
  ∃ L, Archive d (begun d n h) V p L ∧ Book.volume d.1 L = v+fresh n h*d.1.lists

variable {d : Data} {z : Sorted} {p : Sparse} {L : Book} {u : Block}
  {n h a j t v : ℕ} {V : Live}

theorem idle (low : h ≤ d.1.h) (stop : ¬Block.fire n h) (ok : Pass d V n v h p) :
    Pass d V n v (h+1) p := by
  obtain ⟨M,m,count⟩ := ok
  refine ⟨M,m.congr ?_,?_⟩
  · intro u i b _
    simp only [begun,Block.stage low,stop,false_and,or_false]
  rw [fresh_succ,span,ite_eq_right stop,Nat.add_zero]
  exact count

theorem advanceBlock (indexed : Indexed z (size z.1)) (num : size z.1 = n+1)
    (low : h ≤ z.1.1.h) (fire : Block.fire n h) (ok : Pass z.1 V n v h p) :
    Pass z.1 V n v (h+1) (run ((z,Block.recent (n+1) h),p)).1 := by
  obtain ⟨M,m,count⟩ := ok
  let u := Block.recent (n+1) h
  have f : Fresh z.1 n h u := ⟨num,(Block.new low fire).1,(Block.new low fire).2⟩
  obtain ⟨L,b,c⟩ := publish f (indexed.complete u f.done) m low fire rfl
  refine ⟨L,b,?_⟩
  rw [c,count,fresh_succ,span,ite_eq_left fire,Nat.add_mul,Nat.add_assoc]
  rfl

end Publish

theorem commit_spec : ∃ B, Poly Dim.work B ∧
    ∀ (z : Sorted) n V p L, Indexed z (size z.1) → size z.1 = n+1 →
      Archive z.1 (begun z.1 n 0) V p L → let r := commit (z,p)
      (∃ M, Archive z.1 all V r.1 M ∧
        Book.volume z.1.1 M = Book.volume z.1.1 L + fresh n (z.1.1.h+1)*z.1.1.lists) ∧
      r.2 ≤ B z.1.1*(fresh n (z.1.1.h+1)+1) := by
  obtain ⟨c,e,price⟩ := Publish.time
  let f := Carry.factor (Prod.fst : Sorted → Data)
  let t z := c*(f z+1)^e
  have pt : Poly f t := ⟨c,e,fun _ => le_rfl⟩
  have pl : Poly f (fun z => z.1.1.lists+1) := by
    refine ((Poly.param _).plus 1).mono (fun x => ?_)
    change x.1.1.lists+1 ≤ x.1.1.k+x.1.1.h+x.1.1.lists+1
    omega
  obtain ⟨B,⟨a,b,upper⟩,cost⟩ := Carry.price Publish.run sortedInfo (pt.mul pl)
  refine ⟨fun v => a*(v.work+1)^b,⟨a,b,fun _ => le_rfl⟩,?_⟩
  intro z n V p L g num ready
  let s := Book.volume z.1.1 L
  have start : Publish.Pass z.1 V n s 0 p := ⟨L,ready,by simp [fresh_zero,s]⟩
  have step : Carry.Step Publish.run z n (Publish.Pass z.1 V n s)
      (t z*(z.1.1.lists+1)) Prod.fst := by
    refine ⟨num,fun _ l stop _ v => Publish.idle l stop v,?_⟩
    intro j l fire q v
    refine ⟨Publish.advanceBlock g num l fire v,?_⟩
    let u := Block.recent (n+1) j
    have free : Fresh z.1 n j u := ⟨num,(Block.new l fire).1,(Block.new l fire).2⟩
    have bound := price ((z,u),q)
    rw [Publish.amount_eq free] at bound
    exact bound.trans (factor_mul (t z) (2^j) z.1.1.lists)
  obtain ⟨⟨M,h,costs⟩,time⟩ := cost z n _ p step start
  exact ⟨⟨M,h.finish num,costs⟩,time.trans (Nat.mul_le_mul_right _ (upper _))⟩

end GMP.Near.Geo
