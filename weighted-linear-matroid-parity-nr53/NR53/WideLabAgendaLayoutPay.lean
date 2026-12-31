import NR53.WideLabAgendaRecord

/-! Separation of inserted lower intervals and upper records, without using physical storage order as a tie breaker. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Agenda
open Finset Matrix Skew Branched Columns
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n m k b t j o p r : ℕ} {V : Type} [Fintype V] [DecidableEq V] {g h : V}
  {X Y : Type} {ι : Type*} {T U : ι → ℝ} {w : Ids}
  {B : Base V n} {γ : V → Spin.Structure (Fin n)}
  {Γ : V → Spin.Structure (Fin m)} {j₁ : V → Fin m}
  {door base : V → ℕ} {κ ω : Replace.Packet F}
  {κ₁ : Archive F (Fin m)} {κ₀ : Archive F (Fin n)}
variable {x : Files} {a : Plan}

section
variable {key : V → ℕ}

theorem segment_lo (γ : V → Spin.Structure (Fin n)) (door key : V → ℕ) (g : V) :
    Columns.start γ door (door g) ≤ inset γ door key g := Nat.le_add_right _ _

theorem segment_tail (γ : V → Spin.Structure (Fin n)) (door key : V → ℕ) (g : V) :
    inset γ door key g + Columns.size γ g ≤ post γ door (door g) := by
  let b := univ.filter fun h => door h = door g ∧ key h < key g
  have t : g ∉ b := by simp [b]
  have e : insert g b ⊆ univ.filter (fun h => door h = door g) := by
    intro i w
    rcases mem_insert.mp w with rfl|u
    · simp
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp u).2.1⟩
  have s := sum_le_sum_of_subset e (f:=Columns.size γ)
  rw [sum_insert t] at s
  rw [inset,post]
  unfold b at s
  omega

theorem segment_apart (γ : V → Spin.Structure (Fin n)) (p : door g = door h)
    (u : key g < key h) :
    inset γ door key g + Columns.size γ g ≤ inset γ door key h := by
  let b := univ.filter fun i => door i = door g ∧ key i < key g
  have t : g ∉ b := by simp [b]
  have e : insert g b ⊆ univ.filter (fun i => door i = door h ∧ key i < key h) := by
    intro i w
    rcases mem_insert.mp w with rfl|z
    · exact mem_filter.mpr ⟨mem_univ _,p,u⟩
    obtain ⟨_,q,r⟩ := mem_filter.mp z
    exact mem_filter.mpr ⟨mem_univ _,q.trans p,r.trans u⟩
  have s := sum_le_sum_of_subset e (f:=Columns.size γ)
  rw [sum_insert t] at s
  rw [inset,inset]
  unfold b at s
  rw [p] at s ⊢
  omega

theorem start_mono (γ : V → Spin.Structure (Fin n)) (door : V → ℕ) :
    Monotone (Columns.start γ door) := by
  intro i j p
  apply Nat.add_le_add p
  apply sum_le_sum_of_subset
  intro a b
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp b).2.trans_le p⟩

theorem order (γ : V → Spin.Structure (Fin n)) (door : V → ℕ) (p : k < j) :
    post γ door k < Columns.start γ door j := by
  change post γ door k + 1 ≤ _
  rw [← start_one]
  exact start_mono γ door p

theorem start_le (γ : V → Spin.Structure (Fin n)) (door : V → ℕ) (k : ℕ) :
    Columns.start γ door k ≤ post γ door k := Nat.le_add_right _ _

theorem strict (γ : V → Spin.Structure (Fin n)) (door : V → ℕ) :
    StrictMono (post γ door) :=
  fun _ _ b => (order γ door b).trans_le (start_le ..)

end

/-! Partition the old lower tape into its exact vertex blocks. Their total length includes one mandatory root test per cut. -/
section

def packet (γ : V → Spin.Structure (Fin n)) (base : V → ℕ) (g : V) :=
  (range (Columns.size γ g)).image fun i => base g + i

theorem mem_packet :
    o ∈ packet γ base g ↔ base g ≤ o ∧ o ≤ base g+(γ g).nodes := by
  simp only [packet,mem_image,mem_range,Columns.size]
  constructor
  · rintro ⟨j,h,rfl⟩
    omega
  rintro ⟨l,u⟩
  exact ⟨o-base g,by omega,by omega⟩

theorem rank_inj (B : Base V n) : Function.Injective B.rank :=
  fun _ _ p => B.injective (Fin.ext p)

variable (v : Source x B γ j₁ κ ω base)
include v
theorem Source.disjoint : Set.PairwiseDisjoint (univ : Finset V) (packet γ base) := by
  intro g _ h _ ne
  refine disjoint_left.mpr fun i b c => ne (rank_inj B ?_)
  have l := mem_packet.mp b
  have m := mem_packet.mp c
  have y : i < ω.1 := l.2.trans_lt (v.ends g).1
  exact (((v.ends g).2 i y).mpr l).symm.trans (((v.ends h).2 i y).mpr m)

theorem Source.covered : univ.biUnion (packet γ base) = range ω.1 := by
  ext i
  simp only [mem_biUnion,mem_univ,true_and,mem_range,mem_packet]
  constructor
  · rintro ⟨g,_,b⟩
    exact b.trans_lt (v.ends g).1
  intro b
  obtain ⟨g,h⟩ := v.seen i b
  exact ⟨g,((v.ends g).2 i b).mp h⟩

theorem Source.volume : ∑ g, Columns.size γ g = ω.1 := by
  have t (g : V) : (packet γ base g).card = Columns.size γ g :=
    (card_image_of_injective _ (fun i j h => Nat.add_left_cancel h)).trans (card_range _)
  have u := card_biUnion v.disjoint
  rw [v.covered,card_range] at u
  simpa only [t] using u.symm

theorem Source.mass : place x.plan κ.1 = κ.1 + ω.1 := by
  let door := x.door ∘ B.rank
  have h : univ.filter (fun g => door g < κ.1+1) = univ :=
    filter_eq_self.mpr (fun g _ => Nat.lt_succ_of_le (v.first g).1)
  have r := start_one γ door κ.1
  rw [Columns.start,h,v.volume] at r
  rw [v.record.place_eq]
  change post γ door κ.1 = _
  omega

end

/-! All addresses in the mixed postorder are computed from the two header arrays and the cut table. -/
section

namespace Files
variable (x : Files)
def total := x.high.1+x.low.1
def atLow (k : ℕ) := x.party (x.low.2 k).1
def slot (a : Plan) (k : ℕ) :=
  if k < x.high.1 then place a k else
  let i := k-x.high.1
  let r := x.atLow i
  inside a r + (i-a.lo r)
end Files

def displace (x : Files) := x.slot x.plan
def port (x : Files) (B : Base V n) (γ : V → Spin.Structure (Fin n)) (g : V) :=
  inset γ (x.door ∘ B.rank) B.rank g

variable (v : Source x B γ j₁ κ ω base)
include v

theorem Source.total : x.total = κ.1 + ω.1 := by rw [Files.total,v.high,v.low]
theorem Source.above (h : k < κ.1) : displace x k = post γ (x.door ∘ B.rank) k := by
  have t : x.high.1 = κ.1 := congrArg Prod.fst v.high
  rw [displace,Files.slot,t,ite_eq_left h,v.record.place_eq]

theorem Source.under (z : o ∈ packet γ base g) : x.atLow o = B.rank g := by
  have h := mem_packet.mp z
  rw [Files.atLow,v.low]
  exact ((v.ends g).2 _ (h.2.trans_lt (v.ends g).1)).mpr h

theorem Source.below (z : o ∈ packet γ base g) :
    displace x (κ.1+o) = port x B γ g + (o-base g) := by
  have t : x.high.1 = κ.1 := congrArg Prod.fst v.high
  simp only [displace,Files.slot,t,ite_eq_right (not_lt.mpr (Nat.le_add_right _ _)),
    Nat.add_sub_cancel_left,v.under z,v.record.lo,v.record.inset_eq,port]

theorem Source.address (b : k < x.total) :
    (k < κ.1 ∧ displace x k = post γ (x.door ∘ B.rank) k) ∨
      ∃ g t, t < Columns.size γ g ∧ k = κ.1+(base g+t) ∧ displace x k = port x B γ g+t := by
  by_cases r : k < κ.1
  · exact .inl ⟨r,v.above r⟩
  rw [v.total] at b
  obtain ⟨g,p⟩ := v.seen (k-κ.1) (by omega)
  have y := ((v.ends g).2 _ (by omega)).mp p
  refine .inr ⟨g,k-κ.1-base g,?_,by omega,?_⟩
  · rw [Columns.size]
    omega
  have u := v.below (mem_packet.mpr y)
  rwa [Nat.add_sub_of_le (le_of_not_gt r)] at u

theorem Source.port_bound (b : t < Columns.size γ g) : port x B γ g+t < x.total := by
  rw [v.total,← v.mass,v.record.place_eq]
  exact (Nat.add_lt_add_left b _).trans_le ((segment_tail ..).trans
    ((strict γ _).monotone (v.first g).1))

theorem Source.bound (b : k < x.total) : displace x k < x.total := by
  rcases v.address b with ⟨q,h⟩|⟨g,t,r,_,h⟩
  · rw [h,v.total,← v.mass,v.record.place_eq]
    exact strict γ _ q
  rw [h]
  exact v.port_bound r

end

/-! The ascending old pivot key resolves simultaneous insertions at the same door. -/
section
variable {key : V → ℕ}

theorem post_outside (b : t < Columns.size γ g) :
    post γ door k ≠ inset γ door key g+t := by
  rcases lt_or_ge k (door g) with h|h
  · exact ((order γ door h).trans_le ((segment_lo γ door key g).trans (Nat.le_add_right _ _))).ne
  exact ((Nat.add_lt_add_left b _).trans_le ((segment_tail ..).trans
    ((strict γ _).monotone h))).ne'

theorem separated (u : t < Columns.size γ g) (p : door g < door h ∨
    door g = door h ∧ key g < key h) : inset γ door key g+t < inset γ door key h := by
  apply (Nat.add_lt_add_left u _).trans_le
  rcases p with p|⟨p,q⟩
  · exact (segment_tail ..).trans ((order γ door p).le.trans (segment_lo ..))
  exact segment_apart γ p q

theorem port_eq (b : t < Columns.size γ g) (c : r < Columns.size γ h)
    (y : inset γ door B.rank g+t = inset γ door B.rank h+r) : g = h ∧ t = r := by
  by_cases z : g = h
  · subst h
    exact ⟨rfl,Nat.add_left_cancel y⟩
  have p : B.rank g ≠ B.rank h := fun y => z (rank_inj B y)
  rcases (show door g < door h ∨ door g = door h ∧ B.rank g < B.rank h ∨
    door h < door g ∨ door h = door g ∧ B.rank h < B.rank g by omega) with u|u|u
  · have a := separated (key:=B.rank) b (.inl u)
    omega
  · have a := separated b (.inr u)
    omega
  have a := separated c u
  omega

variable (v : Source x B γ j₁ κ ω base)
include v
theorem Source.one (a : k < x.total) (b : j < x.total) (u : displace x k = displace x j) :
    k = j := by
  rcases v.address a with ⟨_,e⟩|⟨g,t,z,r,e⟩ <;>
    rcases v.address b with ⟨_,f⟩|⟨h,p,y,s,f⟩ <;> rw [e,f] at u
  · exact (strict _ _).injective u
  · exact (post_outside (key:=B.rank) y u).elim
  · exact (post_outside (key:=B.rank) z u.symm).elim
  obtain ⟨rfl,rfl⟩ := port_eq (B:=B) z y u
  exact r.trans s.symm

theorem Source.onto (h : o < x.total) : ∃ i < x.total, displace x i = o := by
  let f : Fin x.total → Fin x.total := fun i => ⟨displace x i.val,v.bound i.isLt⟩
  have i : Function.Injective f :=
    fun i j e => Fin.ext (v.one i.isLt j.isLt (congrArg Fin.val e))
  obtain ⟨j,w⟩ := Finite.surjective_of_injective i (⟨o,h⟩ : Fin x.total)
  exact ⟨j.val,j.isLt,congrArg Fin.val w⟩

end

/-! A forward lookup table and its scatter inverse support both old and new address queries. -/
section

def reverseMap (f : Mem ℕ) := scan (fun _ => (0:ℕ)) (fun i z => store z (f i) i)

theorem reverse_ok {f : Mem ℕ} (a : j < k)
    (q : ∀ i < k, f i = f j → i = j) : reverseMap f k (f j) = j := by
  induction k with
  | zero => omega
  | succ k ih =>
    change store (reverseMap f k) (f k) k (f j) = j
    by_cases h : k = j
    · subst k
      rw [store_same]
    rw [store_other _ _ (fun e => h (q _ (by omega) e.symm))]
    exact ih (by omega) (fun i u => q i (by omega))

abbrev Layout := (ℕ × ℕ) × Mem ℕ × Mem ℕ
def forward (x : Files) := tab 0 x.total (displace x)
def layout (x : Files) : Layout :=
  ((x.high.1,x.low.1),forward x,reverseMap (forward x) x.total)

namespace Layout
variable (l : Layout)
def total := l.1.1+l.1.2
def dest := l.2.1
def origin := l.2.2
def high (i : ℕ) := decide (l.origin i < l.1.1)
def lowIndex (i : ℕ) := l.origin i - l.1.1
end Layout

variable (v : Source x B γ j₁ κ ω base)
include v

theorem Source.sizes : (layout x).1 = (κ.1,ω.1) := by
  simp only [layout,v.high,v.low]

omit v in
theorem dest_at (h : k < x.total) : (layout x).dest k = displace x k :=
  tab_in _ _ h

theorem Source.origin_at (h : k < x.total) :
    (layout x).origin (displace x k) = k := by
  rw [← dest_at h]
  apply reverse_ok h
  intro i b e
  apply v.one b h
  change (layout x).dest i = (layout x).dest k at e
  rwa [dest_at b,dest_at h] at e

theorem Source.inverse (h : o < x.total) :
    (layout x).origin o < x.total ∧ displace x ((layout x).origin o) = o := by
  obtain ⟨i,b,rfl⟩ := v.onto h
  rw [v.origin_at b]
  exact ⟨b,rfl⟩

end

/-! Charge each cut's two endpoint searches and insertion search as scalar scans. -/
def pass (x : Files) : ℝ := (x.high.1:ℝ)+x.low.1+1
def cost (x : Files) : ℝ := pass x * ((x.list.1:ℝ)+1)

theorem pass_pos (x : Files) : 1 ≤ pass x := by
  unfold pass
  exact le_add_of_nonneg_left (by positivity)
theorem cost_pos (x : Files) : 1 ≤ cost x :=
  one_le_mul_of_one_le_of_one_le (pass_pos x) (by simp)

theorem read_pay (a : ι → Files × ℕ) :
    Paid F a (fun i => (a i).1.read (a i).2) (fun i => pass (a i).1) := by
  let b : Budget (fun i => pass (a i).1) := fun i => pass_pos _
  let l (i) : ((a i).1.low.1:ℝ) ≤ pass (a i).1 :=
    (le_add_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) (a i).1.high.1)).trans
      (le_add_of_nonneg_right zero_le_one)
  let g (i) : ((a i).1.high.1:ℝ) ≤ pass (a i).1 :=
    (le_add_of_nonneg_right (Nat.cast_nonneg (α:=ℝ) (a i).1.low.1)).trans
      (le_add_of_nonneg_right zero_le_one)
  let u := Fixed.var (F:=F) (X:=Files × ℕ)
  let p := Fixed.var (F:=F) (X:=((Files × ℕ) × ℕ) × ℕ)
  let y := p.fst.fst.fst
  let j := p.fst.fst.snd
  let w := y.fst.snd
  let m := y.fst.fst
  let same := (y.snd.snd.fst.get (w.snd.get p.fst.snd).fst).eq j
  let near := (m.snd.get p.fst.snd).snd.snd.snd.snd.get (y.snd.snd.snd.get j)
  let count := u.fst.fst.snd.fst
  let top := u.fst.fst.fst.fst
  let start := count.payScan count ((same.both (p.snd.eq w.fst)).branch p.fst.snd p.snd)
    a b l
  let last := count.payScan (.num 0) (same.branch (p.fst.snd.inc (.num 1)) p.snd) a b l
  let entry := top.payScan top ((near.both (p.snd.eq m.fst)).branch p.fst.snd p.snd)
    a b g
  exact start.pair (last.pair entry)

theorem paid_plan (a : ι → Files) :
    Paid F a (fun i => (a i).plan) (fun i => cost (a i)) := by
  let t := fun i => (a i).list.1
  let s := fun i => steps (a i).list (0,0,0) (a i).read
  have h : Budget (fun i => cost (a i)) := fun _ => cost_pos _
  have b : Budget (fun i => pass (a i)) := fun _ => pass_pos _
  have q (i) : (t i:ℝ)*pass (a i) ≤ ((1:ℕ):ℝ)*cost (a i) := by
    rw [Nat.cast_one,one_mul,cost,mul_comm]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (b.nonneg i)
  refine Paid.input.snd.fst.pair (Paid.loop (s:=s) h b 1 q Paid.input.snd.fst.fst
    (((Fixed.num 0).pair ((Fixed.num 0).pair (Fixed.num 0))).empty.paid a h) ?_)
  let z := fun j : NR53.Tick t => ((a j.1,j.2.val),s j.1 j.2.val)
  have bp : Budget (fun j : NR53.Tick t => pass (a j.1)) := fun j => b j.1
  let p := Fixed.var (F:=F) (X:=(Files × ℕ) × Mem Slip)
  let k := p.fst.fst.snd.fst.snd.get p.fst.snd
  have r := ((p.fst.fst.pair k).paid z bp).seq (read_pay _)
  let f := Fixed.var (F:=F) (X:=((Files × ℕ) × Mem Slip) × Slip)
  exact (Paid.input.pair r).thenFixed (f.fst.snd.put (f.fst.seq k) f.snd) bp

/-! A bounded number of scans of the cut list suffice to translate one physical address. -/
def unit (a : Plan) : ℝ := (a.list.1:ℝ)+1
theorem unit_pos (a : Plan) : 1 ≤ unit a := by simp [unit]

theorem amount_pay {f : (Plan × ℕ) × ℕ → Bool}
    (a : ι → Plan × ℕ) (q : Fixed F f) :
    Paid F a (fun i => amount (a i).1 (fun j => f (a i,j)) (a i).1.list.1)
      (fun i => unit (a i).1) := by
  let p := Fixed.var (F:=F) (X:=((Plan × ℕ) × ℕ) × ℕ)
  let k := p.fst.fst.fst.fst.snd.get p.fst.snd
  let v := p.fst.fst.fst.snd.get k
  have s := p.snd.inc (((p.fst.fst.pair k).seq q).branch (v.snd.fst.dec v.fst) (.num 0))
  let x := Fixed.var (F:=F) (X:=Plan × ℕ)
  have h : Budget (fun i => unit (a i).1) := fun _ => unit_pos _
  exact (x.fst.fst.fst.payScan (.num 0) s a h
    (fun _ => le_add_of_nonneg_right zero_le_one)).congr (fun i => (as_scan (a i).1 (fun j => f (a i,j)) (a i).1.list.1).symm)

theorem paid_offsets (a : ι → Plan × ℕ) :
    Paid F a (fun i => (place (a i).1 (a i).2,inside (a i).1 (a i).2))
      (fun i => unit (a i).1) := by
  let p := Fixed.var (F:=F) (X:=(Plan × ℕ) × ℕ)
  let d := (p.fst.fst.snd.get p.snd).snd.snd
  let c := p.fst.snd
  let y := (p.fst.fst.snd.get c).snd.snd
  let x := Fixed.var (F:=F) (X:=Plan × ℕ)
  have h : Budget (fun i => unit (a i).1) := fun _ => unit_pos _
  have f := amount_pay a (d.lt c)
  have b := amount_pay a (d.eq c)
  have g := amount_pay a (d.lt y)
  have r := amount_pay a ((d.eq y).both (p.snd.lt c))
  let add := Fixed.var (F:=F) (X:=(ℕ × ℕ) × ℕ)
  let sum := (add.fst.fst.inc add.fst.snd).inc add.snd
  exact (((Paid.input.snd.pair f).pair b).thenFixed sum h).pair
    (((((x.fst.snd.get x.snd).snd.snd.paid a h).pair g).pair r).thenFixed sum h)

theorem paid_slot (a : ι → (Files × Plan) × ℕ) :
    Paid F a (fun i => (a i).1.1.slot (a i).1.2 (a i).2)
      (fun i => unit (a i).1.2) := by
  let p := Fixed.var (F:=F) (X:=(Files × Plan) × ℕ)
  let i := p.snd.dec p.fst.fst.fst.fst.fst
  let j := p.fst.fst.snd.snd.fst.get (p.fst.fst.fst.snd.snd.get i).fst
  let d := p.fst.snd
  let u := i.dec (d.snd.get j).fst
  have h : Budget (fun i => unit (a i).1.2) := fun _ => unit_pos _
  have v := ((d.pair p.snd).paid a h).seq (paid_offsets _)
  have w := ((d.pair j).paid a h).seq (paid_offsets _)
  let z := Fixed.var (F:=F) (X:=((Files × Plan) × ℕ) × ℕ × ℕ)
  exact (Paid.input.pair (v.fst.pair w.snd)).thenFixed
    (Fixed.by_test (z.fst.snd.lt z.fst.fst.fst.fst.fst.fst) z.snd.fst
      (z.snd.snd.inc (z.fst.seq u))) h

/-! Count both full scatter passes and tabulation of the endpoint list. -/
theorem low_time (x : Files) : (x.total:ℝ) ≤ cost x := by
  have q : (x.total:ℝ) ≤ pass x := by
    rw [Files.total,Nat.cast_add]
    exact le_add_of_nonneg_right zero_le_one
  exact q.trans (le_mul_of_one_le_right (zero_le_one.trans (pass_pos _)) (by simp))

theorem fixed_total : Fixed F Files.total :=
  Fixed.left.fst.fst.inc Fixed.left.snd.fst

theorem paid_forward (a : ι → Files) :
    Paid F a (fun i => forward (a i)) (fun i => cost (a i)) := by
  let y := fun i => (a i,(a i).plan)
  have h : Budget (fun i => cost (a i)) := fun _ => cost_pos _
  have p := Paid.input (F:=F) (a:=a) (T:=fun i => cost (a i))
  refine (p.pair (paid_plan a)).seq (Paid.tabulate (a:=y) (n:=fun i => (a i).total)
    (f:=fun i => displace (a i)) h (fun i => unit_pos (a i).plan) 1 ?_
    (Paid.input.fst.thenFixed fixed_total h) ((Fixed.num 0).paid y h) (paid_slot _))
  intro i
  rw [Nat.cast_one,one_mul,Files.total,Nat.cast_add]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (zero_le_one.trans (unit_pos _))

theorem paid_layout (a : ι → Files) :
    Paid F a (fun i => layout (a i)) (fun i => cost (a i)) := by
  have h : Budget (fun i => cost (a i)) := fun _ => cost_pos _
  have p := Paid.input (F:=F) (a:=a) (T:=fun i => cost (a i))
  have w := paid_forward (F:=F) a
  let t := Fixed.var (F:=F) (X:=((ℕ × Mem ℕ) × ℕ) × Mem ℕ)
  have z := ((fixed_total.paid a h).pair w).seq
    (Fixed.left.payScan (Fixed.num 0).empty
      (t.snd.put (t.fst.fst.snd.get t.fst.snd) t.fst.snd)
        _ h (fun i => low_time _))
  exact (p.fst.fst.fst.pair p.fst.snd.fst).pair (w.pair z)

theorem paid_ends (a : ι → Plan) (q : Budget T) (b : ∀ i, ((a i).list.1:ℝ) ≤ T i) :
    Paid F a (fun i => (a i).ends) T := by
  let p := Fixed.var (F:=F) (X:=Plan × ℕ)
  let j := p.fst.fst.snd.get p.snd
  exact Paid.input.fst.fst.pair
    (Fixed.left.fst.payTab (.num 0) ((p.fst.snd.get j).snd.fst.dec (.num 1)) a q b)

end NR53.Wedge.Spin.Deferred.Ledger.Agenda
