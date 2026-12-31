import NR53.PrintFile

/-! Give each real axis and both ends of every compressed pair a numeric address. The final parity pair occupies the last slot. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Bands.Level.Print
open Finset Matrix Module Skew Skew.Hubs Front Wedge Classical Packing
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} {x : Cabinet F} {i j k l : Fin n} {d e q b : ℕ}
  {z : Key n} {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]
  {T : Board F (Fin n) E V} {D : Trail V} {g : E → Key n} {f r : E}
  {u v : V} {t m : ℕ} {root : Fin n → Fin n}
  {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}

section

def wire (x : Cabinet F) (z : Key n) (b : Bool) : Roll.Addr :=
  (codeFor x z + 1,z.2.val,b)

def localAt (x : Cabinet F) (T : Board F (Fin n) E V) (g : E → Key n) (u : V) : Roll.Addr :=
  match T.names.symm u with
  | .inl i => Roll.ordinary i.val
  | .inr (e,b) => wire x (g e) b

def address (x : Cabinet F) (T : Board F (Fin n) E V) (g : E → Key n) :
    Extended V → Roll.Addr
  | none => shade (file x) false
  | some none => shade (file x) true
  | some (some u) => localAt x T g u

@[simp] theorem nameLeg (i : Fin n) :
    localAt x T g (T.names.first i) = Roll.ordinary i.val := by
  simp [localAt,Names.first]

@[simp] theorem nameEnd (e : E) (b : Bool) :
    localAt x T g (T.names.extra e b) = wire x (g e) b := by
  simp [localAt,Names.extra]

theorem classes (x : Cabinet F) (T : Board F (Fin n) E V) (g : E → Key n) (v : V) :
    (∃ i d, Out x T g i d v) ∨ ∃ e, v = T.names.extra e true := by
  obtain ⟨i|⟨e,(_|_)⟩,rfl⟩ := T.names.surjective v
  · exact .inl ⟨_,_,.real _⟩
  · exact .inl ⟨_,_,.tip _⟩
  exact .inr ⟨_,rfl⟩

structure Exact (x : Cabinet F) (T : Board F (Fin n) E V) (D : Trail V) (g : E → Key n)
    (root : Fin n → Fin n) (M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F) : Prop where
  sound : Sound n x
  cached : Cached n x
  reg : Registry (row x n) (piles n x) (currentPin n x) T D g
  trace : Evolution F (row x n) root (Front.paint n x.1.1) (piles n x) (currentPin n x)
    (evalAt n x.1.1.1.2) T D g
  valid : T.Sound D (Front.paint n x.1.1) (leafPrice n x) root (currentPin n x)
    (evalAt n x.1.1.1.2) M
  labels : Matches (row x n) (Front.paint n x.1.1) root

variable (c : Exact x T D g root M)
include c

theorem Exact.slot (e : E) : Slot x (g e) (codeFor x (g e)) :=
  slot_under c.sound (slice_zero c.sound) (c.reg.valid e)

theorem Exact.prices : Quoted x (fun _ => 0) T (Front.paint n x.1.1) g :=
  quoted c.sound c.cached c.trace (slice_zero c.sound) c.reg rfl

theorem Exact.routes : Routed x T g := routed c.sound c.trace (slice_zero c.sound)

theorem Exact.port : Ports x (fun _ => 0) T g :=
  ports c.sound c.trace (slice_zero c.sound) c.reg

theorem Exact.under (u : V) : (localAt x T g u).1 < (file x).1 := by
  obtain ⟨i|⟨e,b⟩,rfl⟩ := T.names.surjective u
  · change (localAt x T g (T.names.first i)).1 < (directory x).1+1
    rw [nameLeg]
    exact Nat.zero_lt_succ _
  change (localAt x T g (T.names.extra e b)).1 < (directory x).1+1
  rw [nameEnd]
  exact Nat.succ_lt_succ (c.slot e).1

end

/-! Verify all cached interval endpoints, the stored last-wide identifiers and a query of the first separating depth. -/
section
variable (c : Exact x T D g root M)

section

include c

theorem Exact.memos (i : Fin n) :
    ((file x).2.2.2.1 i.val) =
      (pick x i.val,extent x i.val,lag (directory x) i.val (depth x i.val+2)) := by
  have h : i.val < width x := i.isLt.trans_eq c.sound.dim.symm
  simp only [file,memo,tab_in _ _ h]
  rfl

theorem Exact.angle (i k : Fin n) : meet (file x) i.val k.val = boundary x i.val k.val :=
  ite_eq_left (i.isLt.trans_eq c.sound.dim.symm)

theorem Exact.fix (i k : Fin n) (b : ℕ) :
    correction (file x) i.val k.val b = drift x i.val k.val 0 b := by
  simp only [correction,wideId,limit,c.memos,drift,Nat.zero_max]
  rfl

structure ReadsOut (x : Cabinet F) (a : Roll.Addr) (i : Fin n) (t : ℕ) : Prop where
  num : a.2.1 = i.val
  face : a.2.2 = false
  hi : top (file x) a = t
  lo : bottom (file x) a = lag (directory x) i.val t

omit c in
theorem ReadsOut.active {a : Roll.Addr} (b : ReadsOut x a i t) (m : ℕ) :
    showing (file x) a m ↔ visible x i.val t m := by
  rw [showing,b.hi,b.lo]
  rfl

theorem Exact.out (a : Out x T g i t u) : ReadsOut x (localAt x T g u) i t := by
  cases a with
  | real i =>
    rw [nameLeg]
    exact ⟨rfl,rfl,rfl,congrArg (fun y => y.2.2) (c.memos i)⟩
  | tip e =>
    rw [nameEnd]
    have q := c.slot e
    refine ⟨rfl,rfl,?_,?_⟩
    · simp only [wire,top,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
      rfl
    simp only [wire,bottom,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,file,memo,
      tab_in _ _ q.1]
    change lag (directory x) (pivotOf x (codeFor x (g e))) _ = _
    rw [q.name c.sound]
    rfl

theorem Exact.sign (a : Out x T g i t u) : T.side u = Front.paint n x.1.1 i := by
  cases a with
  | real => exact c.valid.fits.realSide _
  | tip => exact c.prices.face _

end

/-! Direct charge formulas before and after adding the parity cut. -/
section

include c

def book (x : Cabinet F) (T : Board F (Fin n) E V) :=
  T.finish (evalAt n x.1.1.1.2) (entries n x)

theorem Exact.fee (u : V) : Print.fee (file x) (localAt x T g u) = T.fee u := by
  obtain ⟨i|⟨e,b⟩,rfl⟩ := T.names.surjective u
  · change Print.fee (file x) (localAt x T g (T.names.first i)) = T.fee (T.names.first i)
    rw [Print.fee,ite_eq_right (c.under _).ne,nameLeg,c.prices.real,Nat.zero_max]
    change amount x i.val (limit (file x) i.val) = _
    rw [limit,c.memos]
  change Print.fee (file x) (localAt x T g (T.names.extra e b)) = T.fee (T.names.extra e b)
  rw [Print.fee,ite_eq_right (c.under _).ne,nameEnd]
  simp only [wire,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
  cases b
  · rw [c.prices.high,Nat.zero_max];rfl
  rw [c.prices.low];rfl

theorem Exact.toll (u : Extended V) :
    Print.fee (file x) (address x T g u) = (book x T).fee u := by
  rcases u with _|(_|u)
  · change Print.fee (file x) (shade (file x) false) = (-1:ℤ)+↑(1:ℕ)
    simp [Print.fee,shade]
  · change Print.fee (file x) (shade (file x) true) = -(-1:ℤ)
    simp [Print.fee,shade]
  exact c.fee u

end

/-! Read every orientation of the outward contacts, including the skew transpose and the two same-side zero blocks. -/
section

include c

theorem Exact.forward (a : Out x T g i t u) (b : Out x T g k m v)
    (hi : row x n i = true) (hk : row x n k = false) :
    Print.forward (file x) (localAt x T g u) (localAt x T g v) = T.mat u v := by
  rw [shown c.sound c.cached c.labels c.trace (slice_zero c.sound) a b hi hk]
  simp only [Print.forward,(c.out a).num,(c.out b).num,c.angle,(c.out a).active,
    (c.out b).active,c.fix,outer]
  rfl

theorem Exact.same (a : Out x T g i t u) (b : Out x T g k m v)
    (e : row x n i = row x n k) : T.mat u v = 0 := by
  by_contra y
  have w := (c.valid.fits.legal u v y).1
  rw [c.sign a,c.sign b] at w
  change (if row x n i then (1:ℤ) else -1) + (if row x n k then 1 else -1) = 0 at w
  rw [e] at w
  split at w <;> omega

theorem Exact.across (a : Out x T g i t u) (b : Out x T g k m v) :
    Print.across (file x) (localAt x T g u) (localAt x T g v) = T.mat u v := by
  simp only [Print.across,(c.out a).num,(c.out b).num,show (file x).2.1 = x from rfl,
    ← row_iff (x:=x) (n:=n)]
  cases y : row x n i <;> cases r : row x n k
  · exact (c.same a b (y.trans r.symm)).symm
  · simp [c.forward b a r y,c.valid.fits.alt.entry v u]
  · simpa using c.forward a b y r
  exact (c.same a b (y.trans r.symm)).symm

theorem Exact.install (a : Out x T g i t u) (b : Out x T g k m v) :
    addRoot (file x) (localAt x T g u) (localAt x T g v) =
      plug T.port (entries n x) u v := by
  rw [a.plug c.port c.reg c.valid b]
  simp only [addRoot,(c.out a).num,(c.out b).num,(c.out a).active,(c.out b).active]
  rfl

end

/-! Numeric matrix reads agree with the installed board at every pair of pre-existing vertices. -/
section

include c

theorem Exact.inward (e : E) (a : Out x T g i t u) :
    Print.inward (file x) (localAt x T g (T.names.extra e true)) (localAt x T g u) =
      T.mat (T.names.extra e true) u := by
  rw [hooked c.sound c.cached c.trace (slice_zero c.sound) e a,nameEnd]
  simp only [Print.inward,wire,(c.out a).num,(c.out a).hi,(c.out a).active,
    Nat.add_sub_cancel,c.angle,Fin.val_inj,hook,Nat.zero_max]
  rfl

theorem Exact.contact (u v : V) :
    Print.contact (file x) (localAt x T g u) (localAt x T g v) =
    (T.install (entries n x)).mat u v := by
  change _ = T.mat u v + plug T.port (entries n x) u v
  have y (e : E) : (localAt x T g (T.names.extra e true)).2.2 = true := by
    rw [nameEnd];rfl
  rcases classes x T g u with ⟨i,t,a⟩|⟨e,rfl⟩ <;>
    rcases classes x T g v with ⟨k,m,b⟩|⟨f,rfl⟩
  · simp only [Print.contact,(c.out a).face,(c.out b).face,Bool.false_eq_true,ite_false,
      c.across a b,c.install a b]
  · simp only [Print.contact,(c.out a).face,y,Bool.false_eq_true,ite_false,ite_true,
      c.inward f a,plug_right (inset c.trace f),add_zero]
    exact (c.valid.fits.alt.entry _ _).symm
  · simp only [Print.contact,(c.out b).face,y,Bool.false_eq_true,ite_false,ite_true,
      c.inward e b,plug_left (inset c.trace e),add_zero]
  simp only [Print.contact,y,ite_true,inner c.trace,plug_left (inset c.trace e),add_zero]

end

/-! The final parity pair has a unit connection and no contacts with the old vertices. -/
section

include c

theorem Exact.value (u v : Extended V) :
    Print.value (file x) (address x T g u) (address x T g v) = (book x T).mat u v := by
  rcases u with _|(_|u) <;> rcases v with _|(_|v)
  · simp only [Print.value,address,shade,ite_true,Bool.false_eq_true,ite_false]
    rfl
  · simp only [Print.value,address,shade,ite_true,Bool.false_eq_true,ite_false]
    rfl
  · change Print.value (file x) (shade (file x) false) (localAt x T g v) = (0:F)
    simp [Print.value,shade,(c.under v).ne]
  · simp only [Print.value,address,shade,ite_true,Bool.false_eq_true,ite_false]
    rfl
  · simp only [Print.value,address,shade,ite_true]
    rfl
  · change Print.value (file x) (shade (file x) true) (localAt x T g v) = (0:F)
    simp [Print.value,shade,(c.under v).ne]
  · change Print.value (file x) (localAt x T g u) (shade (file x) false) = -(0:F)
    simp [Print.value,shade,(c.under u).ne]
  · change Print.value (file x) (localAt x T g u) (shade (file x) true) = -(0:F)
    simp [Print.value,shade,(c.under u).ne]
  change Print.value (file x) (localAt x T g u) (localAt x T g v) =
    (T.install (entries n x)).mat u v
  rw [Print.value,ite_eq_right (c.under u).ne,ite_eq_right (c.under v).ne,c.contact]

end

/-! Match the numeric order of paired wires, including the final parity wire, to the vertex names of the book. -/
section

def order {N : ℕ} (d : Fin N ≃ E) : Fin (N+1) ≃ Option E where
  toFun := Fin.lastCases none (fun i => some (d i))
  invFun
    | none => Fin.last N
    | some e => (d.symm e).castSucc
  left_inv := by
    intro i
    induction i using Fin.lastCases <;> simp
  right_inv := by
    rintro (_|e) <;> simp

@[simp] theorem order_last {N : ℕ} (d : Fin N ≃ E) :
    order d (Fin.last N) = none := by simp [order]

@[simp] theorem order_cast {N : ℕ} (d : Fin N ≃ E) (i : Fin N) :
    order d i.castSucc = some (d i) := by simp [order]

def Full (x : Cabinet F) (g : E → Key n) (d : Fin (directory x).1 ≃ E) :=
  ∀ i, Slot x (g (d i)) i.val

include c

theorem Exact.listed : ∃ d, Full x g d := numbering c.sound c.reg

theorem Exact.turn (e : E) (b : Bool) :
    (book x T).turn (some e) b = if (g e).2.val < count x then b else !b := by
  change (if T.side (T.names.extra e false) = 1 then b else !b) = _
  simp only [c.prices.face,c.labels.label,row_iff]

end

/-! Numeric cut membership uses one separating-depth comparison and one comparison between the two creation depths. -/
section

include c

theorem Exact.pivot (e : E) :
    Print.pivot (file x) (codeFor x (g e)) = (g e).2.val := (c.slot e).name c.sound

theorem Exact.old_member (e : E) (u : V) :
    member (file x) (codeFor x (g e)) (localAt x T g u) = true ↔ u ∈ T.cuts.part e := by
  have b : codeFor x (g e)+1 ≠ (file x).1 := (Nat.succ_lt_succ (c.slot e).1).ne
  rw [member,ite_eq_right b,ite_eq_right (c.under u).ne,c.pivot]
  obtain ⟨i|⟨f,d⟩,rfl⟩ := T.names.surjective u
  · change (if codeFor x (g e)+1 = (localAt x T g (T.names.first i)).1 then _ else _) =
      true ↔ T.names.first i ∈ T.cuts.part e
    have a : localAt x T g (T.names (Sum.inl i)) = Roll.ordinary i.val := nameLeg i
    simp only [a,nameLeg,Roll.ordinary,Nat.succ_ne_zero,ite_false,c.angle,
      decide_true,Bool.true_or,Bool.and_true,decide_eq_true_eq,c.routes.real]
    rfl
  have a : localAt x T g (T.names (Sum.inr (f,d))) = wire x (g f) d := nameEnd _ _
  change _ ↔ T.names.extra f d ∈ T.cuts.part e
  rw [a]
  by_cases l : f = e
  · subst f
    simp [wire,c.routes.own]
  have w := (number_unique c.sound (slice_zero c.sound) c.reg).ne (Ne.symm l)
  simp only [wire,top,Nat.add_right_cancel_iff,w,ite_false,Nat.succ_ne_zero,
    Nat.add_sub_cancel,c.angle,decide_false,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq,
    c.routes.other e f l]
  rfl

theorem Exact.dark (u : V) :
    member (file x) (directory x).1 (localAt x T g u) = true ↔
      u ∈ T.dark (evalAt n x.1.1.1.2) := by
  have h : (directory x).1+1 ≠ (localAt x T g u).1 := (c.under u).ne'
  rw [member,ite_eq_right h,ite_eq_left (show (directory x).1+1 = (file x).1 from rfl),
    decide_eq_true_eq]
  have a : (localAt x T g u).2.1 = (T.anchor u).val := by
    obtain ⟨i|⟨e,(_|_)⟩,rfl⟩ := T.names.surjective u
    · change (localAt x T g (T.names.first i)).2.1 = (T.anchor (T.names.first i)).val
      rw [nameLeg,c.valid.original];rfl
    · change (localAt x T g (T.names.extra e false)).2.1 = (T.anchor (T.names.extra e false)).val
      rw [nameEnd,c.reg.anchor];rfl
    change (localAt x T g (T.names.extra e true)).2.1 = (T.anchor (T.names.extra e true)).val
    rw [nameEnd,← c.valid.pair,c.reg.anchor];rfl
  rw [a];rfl

end

/-! Verify the integer-to-name map, swapping the two physical ends when the pivot is a column. -/
section

include c
variable {d₀ : Fin (directory x).1 ≃ E} (a : Full x g d₀)
include a

theorem Exact.arm (e : Fin ((directory x).1+1)) (b : Bool) :
    address x T g ((book x T).names.extra (order d₀ e) ((book x T).turn (order d₀ e) b)) =
      Print.arm (file x) e.val b := by
  induction e using Fin.lastCases with
  | last =>
    rw [order_last,Print.arm,ite_eq_left (show (Fin.last (directory x).1).val + 1 =
      (file x).1 from rfl)]
    have t : (book x T).turn none b = b := by
      change (if (1:ℤ) = 1 then b else !b) = b
      simp
    rw [t]
    cases b <;> rfl
  | cast i =>
    rw [order_cast,c.turn,Print.arm,ite_eq_right
      (show i.castSucc.val+1 ≠ (file x).1 from (Nat.succ_lt_succ i.isLt).ne)]
    have t (r : Bool) :
        address x T g ((book x T).names.extra (some (d₀ i)) r) = wire x (g (d₀ i)) r :=
      nameEnd _ _
    rw [t,wire,(a i).number c.sound]
    have b : Print.pivot (file x) i.castSucc.val = (g (d₀ i)).2.val := (a i).name c.sound
    rw [b]
    rfl

theorem Exact.extra {p : ℕ} (r : Fin p × Bool ≃ Fin n) (e : Fin (file x).1) (b : Bool) :
    address x T g (((book x T).read r (order d₀)).names.extra e b) =
      Print.arm (file x) e.val b := c.arm a e b

omit c a in
theorem legAt {p : ℕ} (r : Fin p × Bool ≃ Fin n) (i : Fin p × Bool) :
    address x T g (((book x T).read r (order d₀)).names.first i) = Roll.ordinary (r i).val :=
  nameLeg _

end

/-! Price sums recover the lengths and every numeric membership test agrees with the reindexed projected cut. -/
section

include c
variable {d₀ : Fin (directory x).1 ≃ E} (a : Full x g d₀)
include a

theorem Exact.member (e : Fin ((directory x).1+1)) (u : Extended V) :
    Print.member (file x) e.val (address x T g u) = true ↔
      u ∈ (book x T).cuts.part (order d₀ e) := by
  change _ ↔ u ∈ (T.cuts.extend (T.dark (evalAt n x.1.1.1.2)) 1).part (order d₀ e)
  induction e using Fin.lastCases with
  | last =>
    rw [order_last]
    have y : (directory x).1+1 = (file x).1 := rfl
    rcases u with _|(_|u)
    · simp [Print.member,address,shade,y,Cuts.extend,oldAt]
    · simp [Print.member,address,shade,y,Cuts.extend,oldAt]
    change Print.member (file x) (directory x).1 (localAt x T g u) = true ↔ _
    rw [c.dark]
    simp [Cuts.extend,oldAt]
  | cast i =>
    rw [order_cast]
    have y : i.val+1 ≠ (file x).1 := (Nat.succ_lt_succ i.isLt).ne
    rcases u with _|(_|u)
    · simp [Print.member,address,shade,y,Cuts.extend,oldAt]
    · simp [Print.member,address,shade,y,Cuts.extend,oldAt]
    change Print.member (file x) i.val (localAt x T g u) = true ↔ _
    rw [← (a i).number c.sound,c.old_member]
    simp [Cuts.extend,oldAt]

theorem Exact.cut {p : ℕ} (r : Fin p × Bool ≃ Fin n) (e : Fin (file x).1) (u : Extended V) :
    Print.member (file x) e.val (address x T g u) = true ↔
      u ∈ ((book x T).read r (order d₀)).cuts.part e := c.member a e u

theorem Exact.len {p : ℕ} (r : Fin p × Bool ≃ Fin n) (e : Fin (file x).1)
    (v : let Z := (book x T).read r (order d₀)
         Z.fee (Z.names.extra e false) + Z.fee (Z.names.extra e true) = Z.cuts.len e) :
    Print.len (file x) e.val = ((book x T).read r (order d₀)).cuts.len e := by
  rw [Print.len,← c.extra a r e false,← c.extra a r e true,c.toll,c.toll]
  exact (congrArg Int.toNat v).trans (Int.toNat_natCast _)

end

end

end NR53.Phys.Bands.Level.Print
