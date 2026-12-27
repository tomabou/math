import ModelMachine

/-!
# Bounds for every counter and array address

`Code.indexPeak` observes the same calls as `Code.run`, including the
intermediate accumulators of folds. It records binary lengths of operands
and results at natural-number instructions and addresses at reads and
comparisons. For loop counters it includes even the iteration count itself,
which bounds both its binary length and those of the enumerated indices.

The logical relation `Code.Safe` additionally tracks the counters in every
returned value, including pairs, options and whole tables. Its rules below
derive the bit bound from the executed steps, without changing the
interpreter or asking for an a priori bound on any constant or loop.
-/

noncomputable section
set_option autoImplicit false
namespace BoundedRank

namespace Outcome
variable {X Y ι : Type}

def loopBits (a : Outcome Y) (f : Y → Outcome Y) (u : ℕ) (v : Y → ℕ) : ℕ → ℕ
  | 0 => u
  | n+1 => max (loopBits a f u v n) (v (loop a f n).value)

def foldBits (a : Outcome Y) (f : ι → Outcome Y) (g : Y × Y → Outcome Y)
    (u : ℕ) (v : ι → ℕ) (w : Y × Y → ℕ) (width : ℕ) : List ι → ℕ
  | [] => u
  | i :: l => max (max (v i) (foldBits a f g u v w width l))
      (w ((f i).value, (fold a f g width l).value))

def seekBits (v : ι → ℕ) : List ι → ℕ
  | [] => 0
  | i :: l => max (v i) (seekBits v l)

end Outcome

namespace Code
variable {K X Y Z W V ι κ : Type} [Field K] [Height K]

def indexPeak : {X Y : Type} → Code K X Y → X → ℕ
  | _, _, .arg, _ => 0
  | _, _, .fst, _ => 0
  | _, _, .snd, _ => 0
  | _, _, .absent, _ => 0
  | _, _, .present, _ => 0
  | _, _, .bit _, _ => 0
  | _, _, .literal n, _ => n.size
  | _, _, .index i, _ => i.val.size
  | _, _, .val, i => i.val.size
  | _, _, .num op, x => max (max x.1.size x.2.size) (op.apply x.1 x.2).size
  | _, _, .cmp _, x => max x.1.size x.2.size
  | _, _, @Code.eqIndex _ _ _ix, x => max (Index.bits x.1) (Index.bits x.2)
  | _, _, @Code.read _ _ _ _ix, x => Index.bits x.2
  | _, _, @Code.getM _ _ _ _ _ix _iy, x => max (Index.bits x.2.1) (Index.bits x.2.2)
  | _, _, .zero, _ => 0
  | _, _, .one, _ => 0
  | _, _, .unary _, _ => 0
  | _, _, .binary _, _ => 0
  | _, _, .isZero, _ => 0
  | _, _, .closed p, _ => indexPeak p ()
  | _, _, .seq p q, x => max (indexPeak p x) (indexPeak q (p.run x).value)
  | _, _, .two p q r, x => max (max (indexPeak p x) (indexPeak q x))
      (indexPeak r ((p.run x).value,(q.run x).value))
  | _, _, .three p q r s, x =>
    max (max (max (indexPeak p x) (indexPeak q x)) (indexPeak r x))
      (indexPeak s ((p.run x).value,(q.run x).value,(r.run x).value))
  | _, _, .branch p q r, x =>
    max (indexPeak p x) (if (p.run x).value then indexPeak q x else indexPeak r x)
  | _, _, .optCase p q r, x =>
    max (indexPeak p x) ((p.run x).value.elim (indexPeak q x) (fun y => indexPeak r (x,y)))
  | _, _, @Code.tab _ _ _ ι _ft _ix body, x =>
    max (Fintype.card ι) (Finset.univ.sup fun i => indexPeak body (x,i))
  | _, _, @Code.mat _ _ _ ι κ _ft _gt _ix _iy body, x =>
    max (Fintype.card (ι × κ)) (Finset.univ.sup fun i => indexPeak body (x,i))
  | _, _, @Code.scan _ _ _ ι _ft _ix body, x =>
    max (Index.enum ι).length (Outcome.seekBits (fun i => indexPeak body (x,i)) (Index.enum ι))
  | _, _, @Code.fold _ _ _ ι _ix p q r, x => max (Index.enum ι).length
      (Outcome.foldBits (p.run ()) (fun i => q.run (x,i)) r.run
        (indexPeak p ()) (fun i => indexPeak q (x,i)) (indexPeak r) (Index.width ι) (Index.enum ι))
  | _, _, .loop n p q, x => max n (Outcome.loopBits (p.run x) (fun y => q.run (x,y))
      (indexPeak p x) (fun y => indexPeak q (x,y)) n)

/-- Safety includes all intermediate counter operations as well as the
structured value leaving the program. -/
def Safe (p : Code K X Y) (gx : Gauge X) (gy : Gauge Y) : Prop :=
  ∀ (x : X) (b : ℕ), gx.fits x b →
    p.indexPeak x ≤ b + (p.run x).steps ∧ gy.fits (p.run x).value (b + (p.run x).steps)

namespace Safe
variable {gx : Gauge X} {gy : Gauge Y} {gz : Gauge Z} {gw : Gauge W} {gv : Gauge V}

theorem arg : (Code.arg : Code K X X).Safe gx gx :=
  fun _ _ h => ⟨Nat.zero_le _,gx.mono h (Nat.le_succ _)⟩

theorem fst : (Code.fst : Code K (X × Y) X).Safe (gx.prod gy) gx :=
  fun _ _ h => ⟨Nat.zero_le _,gx.mono h.1 (Nat.le_succ _)⟩

theorem snd : (Code.snd : Code K (X × Y) Y).Safe (gx.prod gy) gy :=
  fun _ _ h => ⟨Nat.zero_le _,gy.mono h.2 (Nat.le_succ _)⟩

theorem absent : (Code.absent : Code K X (Option Y)).Safe gx gy.opt := by
  intro x b _
  exact ⟨Nat.zero_le _,fun _ h => by cases h⟩

theorem present : (Code.present : Code K Y (Option Y)).Safe gy gy.opt := by
  intro y b h
  refine ⟨Nat.zero_le _,?_⟩
  intro v e
  cases Option.some.inj e
  exact gy.mono h (Nat.le_succ _)

theorem bit (t : Bool) : (Code.bit t : Code K X Bool).Safe gx .blank :=
  fun _ _ _ => ⟨Nat.zero_le _,trivial⟩

theorem literal (n : ℕ) : (Code.literal n : Code K X ℕ).Safe gx .nat := by
  intro x b _
  have h : n.size ≤ b + (n+1) := (Layout.size_le_self _).trans (by omega)
  exact ⟨h,h⟩

theorem index {n : ℕ} (i : Fin n) : (Code.index i : Code K X (Fin n)).Safe gx (.fin n) := by
  intro x b _
  have h : i.val.size ≤ b + (n+1) := (Layout.size_le_self _).trans (by omega)
  exact ⟨h,h⟩

theorem val {n : ℕ} : (Code.val : Code K (Fin n) ℕ).Safe (.fin n) .nat :=
  fun _ _ h => ⟨Nat.le_succ_of_le h,Nat.le_succ_of_le h⟩

theorem num (op : NumOp) :
    (Code.num op : Code K (ℕ × ℕ) ℕ).Safe (.prod .nat .nat) .nat := by
  intro x b h
  have p : x.1.size ≤ b := h.1
  have q : x.2.size ≤ b := h.2
  have r : (op.apply x.1 x.2).size ≤ b+1 := by
    apply Nat.size_le.mpr
    rw [pow_succ]
    have := Nat.size_le.mp p
    have := Nat.size_le.mp q
    cases op <;> simp only [NumOp.apply] <;> omega
  exact ⟨max_le (Nat.le_succ_of_le (max_le p q)) r,r⟩

theorem cmp (op : CmpOp) :
    (Code.cmp op : Code K (ℕ × ℕ) Bool).Safe (.prod .nat .nat) .blank :=
  fun _ _ h => ⟨Nat.le_succ_of_le (max_le h.1 h.2),trivial⟩

private theorem bits [Index ι] {i : ι} {b : ℕ} (h : (Index.gauge ι).fits i b) :
    Index.bits i ≤ b := (Layout.bits_iff _ _ _).mp h

theorem eqIndex [Index ι] :
    (Code.eqIndex : Code K (ι × ι) Bool).Safe (.prod (Index.gauge ι) (Index.gauge ι)) .blank :=
  fun _ _ h => ⟨(max_le (bits h.1) (bits h.2)).trans (Nat.le_add_right _ _),trivial⟩

theorem read [Index ι] :
    (Code.read : Code K ((ι → Y) × ι) Y).Safe (.prod gy.tab (Index.gauge ι)) gy :=
  fun _ _ h => ⟨Nat.le_succ_of_le (bits h.2),gy.mono (h.1 _) (Nat.le_succ _)⟩

theorem getM [Index ι] [Index κ] :
    (Code.getM : Code K (Matrix ι κ Y × ι × κ) Y).Safe
      (.prod gy.mat (.prod (Index.gauge ι) (Index.gauge κ))) gy :=
  fun _ _ h => ⟨Nat.le_succ_of_le (max_le (bits h.2.1) (bits h.2.2)),
    gy.mono (h.1 _ _) (Nat.le_succ _)⟩

theorem zero : (Code.zero : Code K Unit K).Safe .blank .blank :=
  fun _ _ _ => ⟨Nat.zero_le _,trivial⟩

theorem one : (Code.one : Code K Unit K).Safe .blank .blank :=
  fun _ _ _ => ⟨Nat.zero_le _,trivial⟩

theorem unary (op : UnOp) : (Code.unary op : Code K K K).Safe .blank .blank :=
  fun _ _ _ => ⟨Nat.zero_le _,trivial⟩

theorem binary (op : BinOp) :
    (Code.binary op : Code K (K × K) K).Safe (.prod .blank .blank) .blank :=
  fun _ _ _ => ⟨Nat.zero_le _,trivial⟩

theorem isZero : (Code.isZero : Code K K Bool).Safe .blank .blank :=
  fun _ _ _ => ⟨Nat.zero_le _,trivial⟩

theorem closed {p : Code K Unit Y} (hp : p.Safe .blank gy) :
    (Code.closed p : Code K X Y).Safe gx gy :=
  fun _ b _ => hp () b trivial

theorem seq {p : Code K X Y} {q : Code K Y Z} (hp : p.Safe gx gy) (hq : q.Safe gy gz) :
    (Code.seq p q).Safe gx gz := by
  intro x b h
  obtain ⟨u,v⟩ := hp x b h
  obtain ⟨w,z⟩ := hq _ _ v
  rw [indexPeak,run]
  simp only [Outcome.follow,← Nat.add_assoc]
  exact ⟨max_le (u.trans (Nat.le_add_right _ _)) w,z⟩

theorem two {p : Code K X Y} {q : Code K X Z} {r : Code K (Y × Z) W}
    (hp : p.Safe gx gy) (hq : q.Safe gx gz) (hr : r.Safe (gy.prod gz) gw) :
    (Code.two p q r).Safe gx gw := by
  intro x b h
  obtain ⟨u,v⟩ := hp x b h
  obtain ⟨w,z⟩ := hq x b h
  obtain ⟨a,c⟩ := hr ((p.run x).value,(q.run x).value) (b+(p.run x).steps+(q.run x).steps)
    ⟨gy.mono v (by omega),gz.mono z (by omega)⟩
  rw [indexPeak,run]
  simp only [Outcome.follow,← Nat.add_assoc]
  exact ⟨max_le (max_le (by omega) (by omega)) a,c⟩

theorem three {p : Code K X Y} {q : Code K X Z} {r : Code K X W} {s : Code K (Y × Z × W) V}
    (hp : p.Safe gx gy) (hq : q.Safe gx gz) (hr : r.Safe gx gw)
    (hs : s.Safe (gy.prod (gz.prod gw)) gv) :
    (Code.three p q r s).Safe gx gv := by
  intro x b h
  obtain ⟨u,v⟩ := hp x b h
  obtain ⟨w,z⟩ := hq x b h
  obtain ⟨a,c⟩ := hr x b h
  obtain ⟨d,e⟩ := hs ((p.run x).value,(q.run x).value,(r.run x).value)
    (b+(p.run x).steps+(q.run x).steps+(r.run x).steps)
    ⟨gy.mono v (by omega),gz.mono z (by omega),gw.mono c (by omega)⟩
  rw [indexPeak,run]
  simp only [Outcome.follow,← Nat.add_assoc]
  exact ⟨max_le (max_le (max_le (by omega) (by omega)) (by omega)) d,e⟩

theorem branch {p : Code K X Bool} {q r : Code K X Y}
    (hp : p.Safe gx .blank) (hq : q.Safe gx gy) (hr : r.Safe gx gy) :
    (Code.branch p q r).Safe gx gy := by
  intro x b h
  have u := (hp x b h).1
  rw [indexPeak,run]
  split
  · obtain ⟨v,w⟩ := hq x b h
    simp only [Outcome.pay,Outcome.follow]
    exact ⟨max_le (by omega) (by omega),gy.mono w (by omega)⟩
  · obtain ⟨v,w⟩ := hr x b h
    simp only [Outcome.pay,Outcome.follow]
    exact ⟨max_le (by omega) (by omega),gy.mono w (by omega)⟩

theorem optCase {p : Code K X (Option Y)} {q : Code K X Z} {r : Code K (X × Y) Z}
    (hp : p.Safe gx gy.opt) (hq : q.Safe gx gz) (hr : r.Safe (gx.prod gy) gz) :
    (Code.optCase p q r).Safe gx gz := by
  intro x b h
  obtain ⟨u,v⟩ := hp x b h
  rw [indexPeak,run]
  cases e : (p.run x).value with
  | none =>
    obtain ⟨w,z⟩ := hq x b h
    simp only [Option.elim,Outcome.pay,Outcome.follow]
    exact ⟨max_le (by omega) (by omega),gz.mono z (by omega)⟩
  | some y =>
    obtain ⟨w,z⟩ := hr (x,y) (b+(p.run x).steps) ⟨gx.mono h (by omega),v y e⟩
    simp only [Option.elim,Outcome.pay,Outcome.follow]
    exact ⟨max_le (by omega) (by omega),gz.mono z (by omega)⟩

section
variable [Index ι] [Fintype ι]

omit [Field K] [Height K] in
private theorem table_budget (body : ι → Outcome Y) :
    Fintype.card ι + ∑ i, (body i).steps ≤ (Outcome.table body).steps := by
  have u : ∑ i, (1+(body i).steps) ≤
      ∑ i, ((body i).steps + Index.width ι + 2) :=
    Finset.sum_le_sum (fun i _ => by omega)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at u
  exact u.trans (Nat.le_add_left _ _)

theorem tab {p : Code K (X × ι) Y} (hp : p.Safe (gx.prod (Index.gauge ι)) gy) :
    (Code.tab p).Safe gx gy.tab := by
  intro x b h
  let f := fun i : ι => p.run (x,i)
  have m := table_budget f
  have a (i : ι) : p.indexPeak (x,i) ≤ b + (Outcome.table f).steps ∧
      gy.fits (f i).value (b + (Outcome.table f).steps) := by
    have e := Layout.fits_enum Index.layout i
    change (Index.gauge ι).fits i (Index.enum ι).length at e
    rw [Index.length_enum] at e
    obtain ⟨u,v⟩ := hp (x,i) (b+Fintype.card ι)
      ⟨gx.mono h (Nat.le_add_right _ _), (Index.gauge ι).mono e (Nat.le_add_left _ _)⟩
    have z : (f i).steps ≤ ∑ j, (f j).steps :=
      Finset.single_le_sum (f := fun j => (f j).steps) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have d : b + Fintype.card ι + (f i).steps ≤ b + (Outcome.table f).steps := by omega
    exact ⟨u.trans d, gy.mono v d⟩
  exact ⟨max_le ((Nat.le_add_right _ _).trans (m.trans (Nat.le_add_left _ _)))
    (Finset.sup_le (fun i _ => (a i).1)), fun i => (a i).2⟩

theorem mat [Index κ] [Fintype κ] {p : Code K (X × ι × κ) Y}
    (hp : p.Safe (gx.prod ((Index.gauge ι).prod (Index.gauge κ))) gy) :
    (Code.mat p).Safe gx gy.mat := by
  intro x b h
  have t := tab (ι := ι × κ) (p := p) (gx := gx) (gy := gy) hp x b h
  exact ⟨t.1,fun i j => t.2 (i,j)⟩

end

theorem loop (n : ℕ) {p : Code K X Y} {q : Code K (X × Y) Y}
    (hp : p.Safe gx gy) (hq : q.Safe (gx.prod gy) gy) :
    (Code.loop n p q).Safe gx gy := by
  intro x b h
  let f := fun y : Y => q.run (x,y)
  let g := fun y : Y => q.indexPeak (x,y)
  let out := Outcome.loop (p.run x) f
  let bits := Outcome.loopBits (p.run x) f (p.indexPeak x) g
  suffices m : max n (bits n) ≤ b + (out n).steps ∧ gy.fits (out n).value (b + (out n).steps) from m
  induction n with
  | zero =>
    obtain ⟨u,v⟩ := hp x b h
    exact ⟨max_le (Nat.zero_le _) (u.trans (Nat.le_succ _)),gy.mono v (Nat.le_succ _)⟩
  | succ n ih =>
    obtain ⟨u,v⟩ := hq (x,(out n).value) (b+(out n).steps)
      ⟨gx.mono h (Nat.le_add_right _ _),ih.2⟩
    change g (out n).value ≤ b + (out n).steps + (f (out n).value).steps at u
    change gy.fits (f (out n).value).value (b + (out n).steps + (f (out n).value).steps) at v
    have r := ih.1
    change max (n+1) (max (bits n) (g (out n).value)) ≤
      b+((out n).steps+(f (out n).value).steps+2) ∧
      gy.fits (f (out n).value).value (b+((out n).steps+(f (out n).value).steps+2))
    exact ⟨by omega,gy.mono v (by omega)⟩

section
variable [Index ι]

omit [Field K] [Height K] in
private theorem enumInput {x : X} {b : ℕ} (h : gx.fits x b) (i : ι) :
    (gx.prod (Index.gauge ι)).fits (x,i) (b+(Index.enum ι).length) :=
  ⟨gx.mono h (Nat.le_add_right _ _),
   (Index.gauge ι).mono (Layout.fits_enum _ i) (Nat.le_add_left _ _)⟩

theorem scan [Fintype ι] {p : Code K (X × ι) (Option Y)}
    (hp : p.Safe (gx.prod (Index.gauge ι)) gy.opt) :
    (Code.scan p).Safe gx gy.opt := by
  intro x b h
  let f := fun i : ι => p.run (x,i)
  let g := fun i : ι => p.indexPeak (x,i)
  let out := Outcome.seek f (Index.width ι)
  let peak := Outcome.seekBits g
  let L := (Index.enum ι).length
  have aux (l : List ι) : l.length ≤ (out l).steps ∧
      peak l ≤ b+L+(out l).steps-l.length ∧
      gy.opt.fits (out l).value (b+L+(out l).steps-l.length) := by
    induction l with
    | nil => exact ⟨Nat.zero_le _,Nat.zero_le _,fun _ e => by cases e⟩
    | cons i l ih =>
      obtain ⟨u,v⟩ := hp (x,i) _ (enumInput h i)
      change g i ≤ b + L + (f i).steps at u
      change gy.opt.fits (f i).value (b + L + (f i).steps) at v
      obtain ⟨a,c,d⟩ := ih
      change l.length+1 ≤ (f i).steps + (out l).steps + Index.width ι + 2 ∧
        max (g i) (peak l) ≤ b + L + ((f i).steps + (out l).steps + Index.width ι + 2) -
          (l.length+1) ∧
        gy.opt.fits (match (f i).value with | none => (out l).value | some y => some y)
          (b + L + ((f i).steps + (out l).steps + Index.width ι + 2) - (l.length+1))
      refine ⟨by omega,by omega,?_⟩
      cases e : (f i).value with
      | none => exact gy.opt.mono d (by omega)
      | some y =>
        rw [e] at v
        exact gy.opt.mono v (by omega)
  obtain ⟨u,v,w⟩ := aux (Index.enum ι)
  have e : b+L+(out (Index.enum ι)).steps-L = b+(out (Index.enum ι)).steps := by omega
  rw [e] at v w
  exact ⟨max_le (u.trans (Nat.le_add_left _ _)) v,w⟩

theorem fold {p : Code K Unit Y} {q : Code K (X × ι) Y} {r : Code K (Y × Y) Y}
    (hp : p.Safe .blank gy) (hq : q.Safe (gx.prod (Index.gauge ι)) gy)
    (hr : r.Safe (gy.prod gy) gy) :
    (Code.fold p q r).Safe gx gy := by
  intro x b h
  let f := fun i : ι => q.run (x,i)
  let g := fun i : ι => q.indexPeak (x,i)
  let out := Outcome.fold (p.run ()) f r.run (Index.width ι)
  let peak := Outcome.foldBits (p.run ()) f r.run (p.indexPeak ()) g r.indexPeak (Index.width ι)
  let L := (Index.enum ι).length
  have aux (l : List ι) : l.length ≤ (out l).steps ∧
      peak l ≤ b+L+(out l).steps-l.length ∧
      gy.fits (out l).value (b+L+(out l).steps-l.length) := by
    induction l with
    | nil => exact ⟨Nat.zero_le _,hp () (b+L) trivial⟩
    | cons i l ih =>
      obtain ⟨u,v⟩ := hq (x,i) _ (enumInput h i)
      change g i ≤ b + L + (f i).steps at u
      change gy.fits (f i).value (b + L + (f i).steps) at v
      obtain ⟨a,c,d⟩ := ih
      let z := ((f i).value,(out l).value)
      obtain ⟨w,y⟩ := hr z (b+L+(f i).steps+(out l).steps-l.length)
        ⟨gy.mono v (by omega),gy.mono d (by omega)⟩
      let t := (f i).steps + (out l).steps + (r.run z).steps + (Index.width ι + 2)
      change l.length+1 ≤ t ∧
        max (max (g i) (peak l)) (r.indexPeak z) ≤ b+L+t-(l.length+1) ∧
        gy.fits (r.run z).value (b+L+t-(l.length+1))
      unfold t
      exact ⟨by omega,by omega,gy.mono y (by omega)⟩
  obtain ⟨u,v,w⟩ := aux (Index.enum ι)
  have e : b+L+(out (Index.enum ι)).steps-L = b+(out (Index.enum ι)).steps := by omega
  rw [e] at v w
  exact ⟨max_le (u.trans (Nat.le_add_left _ _)) v,w⟩

end
end Safe
end Code
end BoundedRank
