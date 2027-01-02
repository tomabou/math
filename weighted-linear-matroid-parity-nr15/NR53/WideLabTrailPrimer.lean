import NR53.WideLabTrailUpdate
import NR53.RemapData

/-! Choose the later arrival to recover the contact before the common shear. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Contacts.Remap.Trail
open Finset Nested PartialMove Grove
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {x : Work F} {w : Grove} {U V : Grid F} {σ : ℝ}
  {i j k a b c p q l m n d r u t o : ℕ}

theorem moment (g : Legal x) (a : i < (rows x k).1) (hj : j < x.width)
    (U : Grid F) (b : p < length x k)
    (v : max (clocks x k ((rows x k).2 i)) (clocks x k j) = p) :
    let y := panel x k U
    let z := if clocks x k j < clocks x k ((rows x k).2 i)
      then collect true false y else collect false true y
    U ((rows x k).2 i) j + read (length x k) z i j =
      execute U (localOps x k) p ((rows x k).2 i) j := by
  have l := (Nat.zero_le _).trans_lt b
  dsimp only
  split
  next e =>
    rw [max_eq_left e.le] at v
    have h := queried true false (panel x k U) l a (hj.trans_le x.wide)
    simp [panel,v,min_eq_left b.le,min_eq_right b.le] at h
    exact (congrArg (U ((rows x k).2 i) j + ·) h).trans
      (accumulation_eq g (row_mem g a).1 hj b.le)
  next e =>
    rw [max_eq_right (le_of_not_gt e)] at v
    have h := queried false true (panel x k U) l a (hj.trans_le x.wide)
    simp [panel,v,min_eq_right b.le] at h
    exact (congrArg (U ((rows x k).2 i) j + ·) h).trans
      (accumulation_eq g (row_mem g a).1 hj b.le)

/-! Write only the rectangular strips selected by an address list. -/
section
variable {A : Type} {S : Bool} {a₀ : Ids} {f : Mem Bool}
  {W V₀ : Grid A}

def peek (s : Bool) (U : Grid A) (i j : ℕ) := if s then U j i else U i j

def put (s : Bool) (U : Grid A) (i j : ℕ) (a : A) :=
  let u := if s then j else i
  let v := if s then i else j
  store U u (store (U u) v a)

theorem peek_put (s : Bool) (U : Grid A) (i j k l : ℕ) (a : A) :
    peek s (put s U i j a) k l = if k = i ∧ l = j then a else peek s U k l := by
  by_cases c : k = i <;> by_cases d : l = j <;> cases s <;> simp [peek,put,store,c,d]

def scatterStep (s : Bool) (a : Ids) (n : ℕ) (v : Grid A) (t : ℕ) (U : Grid A) :=
  put s U (a.2 (t/n)) (t%n) (v (t/n) (t%n))

def sent (s : Bool) (a : Ids) (n : ℕ) (v U : Grid A) := scan U (scatterStep s a n v)
def scatter (s : Bool) (a : Ids) (n : ℕ) (v U : Grid A) := sent s a n v U (a.1*n)

theorem arrive_cell (u : Lists f m a₀) (a : i < a₀.1) (b : j < n)
    (l : t ≤ a₀.1*n) :
    peek S (sent S a₀ n V₀ W t) (a₀.2 i) j =
      if i*n+j < t then V₀ i j else peek S W (a₀.2 i) j := by
  induction t with
  | zero => simp [sent,scan]
  | succ t h =>
    change peek S (put S (sent S a₀ n V₀ W t) (a₀.2 (t/n)) (t%n) (V₀ (t/n) (t%n)))
      (a₀.2 i) j = _
    rw [peek_put,h (Nat.le_of_lt l)]
    have p := (Nat.zero_le _).trans_lt b
    have d : t/n < a₀.1 := (Nat.div_lt_iff_lt_mul p).mpr l
    have e : i*n+j = t ↔ a₀.2 i = a₀.2 (t/n) ∧ j = t%n := by
      constructor
      · rintro rfl
        rw [Nat.mul_comm i n,Nat.add_comm, Nat.add_mul_div_left _ _ p,
          Nat.div_eq_of_lt b,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt b]
        exact ⟨rfl,rfl⟩
      rintro ⟨c,rfl⟩
      rw [u.inject _ a _ d c,mul_comm,add_comm,Nat.mod_add_div]
    by_cases z : i*n+j = t
    · rw [ite_eq_left (e.mp z),ite_eq_left (by omega : i*n+j<t+1),
        u.inject _ a _ d (e.mp z).1,(e.mp z).2]
    rw [ite_eq_right (mt e.mpr z)]
    exact if_congr (by omega) rfl rfl

end

/-! Read back the touched cells and prove the untouched cells are preserved. -/
section
variable {A X : Type} {S : Bool} {a₀ : Ids} {f : Mem Bool}
  {W V₀ : Grid A}

theorem moved_cell (u : Lists f m a₀) (a : i < a₀.1) (b : j < n) :
    peek S (scatter S a₀ n V₀ W) (a₀.2 i) j = V₀ i j := by
  have p : i*n+j < a₀.1*n := calc
    _ < i*n+n := Nat.add_lt_add_left b _
    _ = (i+1)*n := (Nat.succ_mul _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right n a
  rw [scatter,arrive_cell u a b le_rfl,ite_eq_left p]

theorem static_cell (u : Lists f m a₀) (v : f i ≠ true) :
    peek S (scatter S a₀ n V₀ W) i j = peek S W i j := by
  suffices ∀ t ≤ a₀.1*n, peek S (sent S a₀ n V₀ W t) i j = peek S W i j from
    this _ le_rfl
  intro t l
  induction t with
  | zero => rfl
  | succ t h =>
    have p : 0 < n := by by_contra! a; rw [show n = 0 by omega,Nat.mul_zero] at l;omega
    have d : t/n < a₀.1 := (Nat.div_lt_iff_lt_mul p).mpr l
    have e : i ≠ a₀.2 (t/n) := fun r => v (r.symm ▸ (u.valid _ d).2)
    change peek S (put S (sent S a₀ n V₀ W t) (a₀.2 (t/n)) (t%n) (V₀ (t/n) (t%n)))
      i j = _
    rw [peek_put,ite_eq_right (fun a => e a.1)]
    exact h (Nat.le_of_lt l)

end

/-! A single scalar loop scatters a constant-time recipe in either direction. -/
section
variable {A X : Type}

abbrev Parcel (X A : Type) := (Ids × ℕ) × Grid A × X

theorem paid_scatter (s : Bool) (z : ι → Parcel X A) {v : (X × ℕ) × ℕ → A}
    (p : Fixed F v) (b : Budget T)
    (u : ∀ i, ((z i).1.1.1:ℝ)*(z i).1.2 ≤ T i) :
    Paid F z (fun i => scatter s (z i).1.1 (z i).1.2
      (fun a l => v (((z i).2.2,a),l)) (z i).2.1) T := by
  have x := Fixed.var (F:=F) (X:=Parcel X A)
  have y := Fixed.var (F:=F) (X:=(Parcel X A × ℕ) × Grid A)
  have a := y.fst.fst
  have j := y.fst.snd.rem a.fst.snd
  have k := y.fst.snd.quot a.fst.snd
  have i := a.fst.fst.snd.get k
  have r := (Fixed.bit s).branch j i
  have c := (Fixed.bit s).branch i j
  have h := ((a.snd.snd.pair k).pair j).seq p
  exact (x.fst.fst.fst.times x.fst.snd).payScan x.snd.fst
    (y.snd.put r ((y.snd.get r).put c h)) z b (fun i => by rw [Nat.cast_mul];exact u i)

end

/-! Fill both strips from the same entry snapshot and factor log. -/
abbrev Ticket (F : Type) := ℕ × F × F × F
abbrev State (F : Type) := Grid F × Grid (Ticket F)
abbrev MatrixBatch (F : Type) := Grid F × Ids × ℕ × Mem (Grid F)

def rowData (x : Work F) (k : ℕ) (U : Grid F) : MatrixBatch F :=
  (U,rows x k,length x k,collect false false (panel x k U))

def colData (x : Work F) (k : ℕ) (U : Grid F) : MatrixBatch F :=
  (U,cols x k,length x k,collect false false (stripe x k U))

def writeValue (s : Bool) (a : MatrixBatch F) (i j : ℕ) :=
  peek s a.1 (a.2.1.2 i) j + read a.2.2.1 a.2.2.2 i j

def updateRows (x : Work F) (k : ℕ) (U : Grid F) :=
  scatter false (rows x k) x.width (writeValue false (rowData x k U)) U

def updateAll (x : Work F) (k : ℕ) (U : Grid F) :=
  scatter true (cols x k) x.d (writeValue true (colData x k U)) (updateRows x k U)

theorem rows_correct (g : Legal x) (l : 0 < length x k)
    (hi : i < x.d) (hj : j < x.width) (f : i ∈ (grove x).area k) :
    updateRows x k U i j = execute U (localOps x k) (length x k) i j := by
  obtain ⟨b,v,rfl⟩ := row_slot x hi f
  exact (moved_cell (S:=false) (W:=U) (V₀:=writeValue false (rowData x k U))
    (enumerate_spec ((grove x).mask k) x.d) v hj).trans (row_full g l v hj U)

theorem cols_correct (g : Legal x) (l : 0 < length x k)
    (hi : i < x.d) (hj : j < x.width) (f : j ∈ (grove x).area k) :
    updateAll x k U i j = execute U (localOps x k) (length x k) i j := by
  obtain ⟨b,v,rfl⟩ := col_slot x hj f
  exact (moved_cell (S:=true) (W:=updateRows x k U) (V₀:=writeValue true (colData x k U))
    (enumerate_spec ((grove x).mask k) x.width) v hi).trans (col_full g l hi v U)

/-! Preserve the first common support and its two line factors. -/
theorem off (x : Work F) (u : i < x.width)
    (v : i ∉ (grove x).area k) : (grove x).mask k i ≠ true :=
  fun e => v (mem_filter.mpr ⟨mem_range.mpr u,e⟩)

theorem update_correct (g : Legal x) (l : 0 < length x k)
    (a : matchesAt x U (before x k)) :
    matchesAt x (updateAll x k U) (before x (k+1)) := by
  intro i f j h
  refine Eq.trans ?_ (all_steps g a i f j h)
  by_cases v : j ∈ (grove x).area k
  · exact cols_correct g l f h v
  have z : updateAll x k U i j = updateRows x k U i j :=
    static_cell (S:=true) (W:=updateRows x k U) (V₀:=writeValue true (colData x k U))
      (j:=i) (n:=x.d) (enumerate_spec ((grove x).mask k) x.width) (off x h v)
  rw [z]
  by_cases w : i ∈ (grove x).area k
  · exact rows_correct g l f h w
  have r : updateRows x k U i j = U i j :=
    static_cell (S:=false) (W:=U) (V₀:=writeValue false (rowData x k U))
      (j:=j) (n:=x.width) (enumerate_spec ((grove x).mask k) x.d)
      (off x (f.trans_le g.size) w)
  exact r.trans (unaffected g (f.trans_le g.size) h w v U le_rfl).symm

abbrev Fresh (F : Type) := State F × Report F × Mem ℕ × Mem Bool ×
  Mem (Grid F) × Mem (Grid F)

def fresh (x : Work F) (k : ℕ) (z : State F) : Fresh F :=
  let y := panel x k z.1
  (z,y,step x k,(grove x).mask k,collect true false y,collect false true y)

def memory (a : Fresh F) (b j : ℕ) : Ticket F :=
  let y := a.2.1
  let i := y.2.2.1.2 b
  let old := a.1.2 i j
  let u := a.2.2.2
  if u.1 j then
    if old.1 = 0 then
      let i₀ := y.2.2.2 i
      let j₀ := y.2.2.2 j
      let t := max i₀ j₀
      (a.2.2.1 t + 1,a.1.1 i j + read y.1.1
        (if j₀ < i₀ then u.2.1 else u.2.2) b j,
        y.2.1.1 t i,y.2.1.2 t j)
    else old
  else old

def tickets (x : Work F) (k : ℕ) (z : State F) :=
  scatter false (rows x k) x.width (memory (fresh x k z)) z.2

/-! A first arrival stores the requested chronological entry exactly once. -/
section
variable {z : State F}

def datum (x : Work F) (o i j : ℕ) : Ticket F :=
  (o+1,x.atStep o i j,vec (x.tasks o) (x.atStep o) i,cov (x.tasks o) (x.atStep o) j)

theorem ticket_value (g : Legal x) (u : matchesAt x z.1 (before x k))
    (a : b < (rows x k).1) (f : (rows x k).2 b = i)
    (hj : j < x.width) (h : j ∈ (grove x).area k)
    (v : (z.2 i j).1 = 0)
    (e : (grove x).First o i j) (r : o < x.count) (d : (grove x).tops o = k) :
    memory (fresh x k z) b j = datum x o i j := by
  subst i
  have hi := (row_mem g a).1
  obtain ⟨p,l,w⟩ := located r d
  have c : max (clocks x k ((rows x k).2 b)) (clocks x k j) = p := by
    rw [clocks,tab_in _ _ (hi.trans_le g.size),tab_in _ _ hj]
    exact arrive g l w e
  have q := (e.left.resolve_left r.ne).2
  have y := (e.right.resolve_left r.ne).2
  have t := (moment g a hj z.1 l c).trans (local_step g u l w hi hj q y)
  have m := saved g u l w hi hj q y
  simp only [memory,fresh,panel,(mem_filter.mp h).2,ite_true,v,c,w,datum]
  exact Prod.ext rfl (Prod.ext t (Prod.ext m.1 m.2))

theorem keep_ticket (g : Legal x) (hi : i < x.d) (hj : j < x.width)
    (v : (z.2 i j).1 ≠ 0 ∨ i ∉ (grove x).area k ∨ j ∉ (grove x).area k) :
    tickets x k z i j = z.2 i j := by
  by_cases e : i ∈ (grove x).area k
  · obtain ⟨b,t,rfl⟩ := row_slot x hi e
    have y : tickets x k z ((rows x k).2 b) j = memory (fresh x k z) b j :=
      moved_cell (S:=false) (W:=z.2) (V₀:=memory (fresh x k z))
        (enumerate_spec ((grove x).mask k) x.d) t hj
    rw [y]
    rcases v with v|v|v
    · simp [memory,fresh,panel,v]
    · exact (v e).elim
    simp [memory,fresh,panel,off x hj v]
  exact static_cell (S:=false) (j:=j) (W:=z.2) (V₀:=memory (fresh x k z))
    (n:=x.width) (enumerate_spec ((grove x).mask k) x.d) (off x (hi.trans_le g.size) e)

/-! Tickets are filled exactly when the heavy chain of the earliest common slot completes. -/
def seen (x : Work F) (k o : ℕ) := o < x.count ∧ (grove x).tops o < k

structure Invariant (x : Work F) (k : ℕ) (z : State F) : Prop where
  atEntry : matchesAt x z.1 (before x k)
  ready : ∀ i < x.d, ∀ j < x.width, ∀ o, (grove x).First o i j →
    seen x k o → z.2 i j = datum x o i j
  later : ∀ i < x.d, ∀ j < x.width, ∀ o, (grove x).First o i j →
    ¬seen x k o → (z.2 i j).1 = 0

theorem ticket_ready (g : Legal x) (u : Invariant x k z)
    (hi : i < x.d) (hj : j < x.width) (e : (grove x).First o i j)
    (v : seen x (k+1) o) : tickets x k z i j = datum x o i j := by
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ v.2) with t|t
  · have m := (g.order.picked v.1).2.2.2
    rw [t] at m
    obtain ⟨b,h,f⟩ := row_slot x hi (m (e.left.resolve_left v.1.ne).2)
    have w : tickets x k z ((rows x k).2 b) j = memory (fresh x k z) b j :=
      moved_cell (S:=false) (W:=z.2) (V₀:=memory (fresh x k z))
        (enumerate_spec ((grove x).mask k) x.d) h hj
    rw [f] at w
    exact w.trans (ticket_value g u.atEntry h f hj (m (e.right.resolve_left v.1.ne).2)
      (u.later i hi j hj o e (fun a => a.2.ne t)) e v.1 t)
  have v := u.ready i hi j hj o e ⟨v.1,t⟩
  exact (keep_ticket g hi hj (.inl (by rw [v]; exact Nat.succ_ne_zero _))).trans v

theorem ticket_later (g : Legal x) (u : Invariant x k z)
    (a : k < x.count) (f : (grove x).tops k = k)
    (hi : i < x.d) (hj : j < x.width) (e : (grove x).First o i j)
    (v : ¬seen x (k+1) o) : (tickets x k z i j).1 = 0 := by
  have r : i ∉ (grove x).area k ∨ j ∉ (grove x).area k := by
    by_contra! q
    have l := e.minimal (.inr ⟨a,q.1⟩) (.inr ⟨a,q.2⟩)
    have b := l.trans_lt a
    have d := top_le g.order l a (e.left.resolve_left b.ne).2 q.1
    exact v ⟨b,Nat.lt_succ_of_le (d.trans_eq f)⟩
  rw [keep_ticket g hi hj (.inr r)]
  exact u.later i hi j hj o e (fun t => v ⟨t.1,Nat.lt_succ_of_lt t.2⟩)

/-! Recover the earliest common contact and line factors, including the synthetic outer contact. -/
def origin (x : Work F) : State F := (x.view,fun _ _ => (0,0,0,0))
def active (x : Work F) (k : ℕ) (z : State F) := (updateAll x k z.1,tickets x k z)
def runAt (x : Work F) (k : ℕ) (z : State F) :=
  if (grove x).tops k = k then active x k z else z
def launch (x : Work F) := scan (origin x) (runAt x)
def solved (x : Work F) := launch x x.count

theorem length_pos (a : k < x.count) (v : (grove x).tops k = k) : 0 < length x k := by
  obtain ⟨i,h,_⟩ := located a v
  exact (Nat.zero_le _).trans_lt h

theorem iterate (g : Legal x) (u : Invariant x k z) (a : k < x.count) :
    Invariant x (k+1) (runAt x k z) := by
  rw [runAt]
  split
  next v =>
    exact ⟨update_correct g (length_pos a v) u.atEntry,
      fun _ h _ j _ y => ticket_ready g u h j y,
      fun _ h _ j _ y => ticket_later g u a v h j y⟩
  next v =>
    refine ⟨by rw [skip g v];exact u.atEntry,?_,?_⟩
    · intro i hi j hj o r b
      refine u.ready i hi j hj o r ⟨b.1,?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ b.2) with t|t
      · exact (v (by simpa only [t] using g.order.fixed b.1)).elim
      exact t
    intro i hi j hj o r b
    exact u.later i hi j hj o r (fun t => b ⟨t.1,Nat.lt_succ_of_lt t.2⟩)

theorem final_state (g : Legal x) : Invariant x x.count (solved x) := by
  suffices ∀ k ≤ x.count, Invariant x k (launch x k) from this _ le_rfl
  intro k h
  induction k with
  | zero =>
    refine ⟨?_,fun _ _ _ _ _ _ b => (Nat.not_lt_zero _ b.2).elim,fun _ _ _ _ _ _ _ => rfl⟩
    rw [empty]
    exact fun _ _ _ _ => rfl
  | succ k ih =>
    exact iterate g (ih (Nat.le_of_lt h)) h

def answerAt (n : ℕ) (z : State F) (i j : ℕ) : Ticket F :=
  let t := z.2 i j
  if t.1 = 0 then (n,z.1 i j,0,0)
  else (t.1-1,t.2)

theorem answer_value (g : Legal x) (hi : i < x.d) (hj : j < x.width)
    (v : (grove x).First o i j) :
    answerAt x.count (solved x) i j =
      (o,x.atStep o i j,
        if o < x.count then (vec (x.tasks o) (x.atStep o) i,cov (x.tasks o) (x.atStep o) j)
        else (0,0)) := by
  have a := final_state g
  rcases (show o ≤ x.count from v.bound).eq_or_lt with r|r
  · subst o
    have l := a.later i hi j hj _ v (fun t => (lt_irrefl _ t.1))
    have y := a.atEntry i hi j hj
    rw [full g] at y
    simp [answerAt,l,y]
  have l := a.ready i hi j hj _ v ⟨r,(g.order.picked r).2.1⟩
  simp [answerAt,l,datum,r]

end

/-! The two rectangular invoices pay for all coordinate accesses in one chain. -/
section

def amount (σ : ℝ) (x : Work F) (k : ℕ) :=
  invoice σ (panel x k x.view) + invoice σ (stripe x k x.view)

theorem invoice_nn (σ : ℝ) (a : Report F) : 0 ≤ invoice σ a :=
  (WideChoice.nonneg ..).trans (rate_le ..)

theorem panel_le (σ : ℝ) (x : Work F) (k : ℕ) (U : Grid F) :
    invoice σ (panel x k U) ≤ amount σ x k :=
  le_add_of_nonneg_right (invoice_nn ..)

theorem stripe_le (σ : ℝ) (x : Work F) (k : ℕ) (U : Grid F) :
    invoice σ (stripe x k U) ≤ amount σ x k :=
  le_add_of_nonneg_left (invoice_nn ..)

theorem many (l : 0 < n) (b : ℕ) : b ≤ (b/n+1)*n := by
  rw [Nat.succ_mul]
  have t : b%n + b/n*n = b := by rw [mul_comm,Nat.mod_add_div]
  have := Nat.mod_lt b l
  omega

theorem invoice_area (a : Report F) (l : 0 < a.1.1) (s : 2 ≤ σ) :
    (a.2.2.1.1:ℝ)*a.1.2 ≤ invoice σ a := by
  have v : (a.2.2.1.1:ℝ) ≤ (blocks a:ℝ)*a.1.1 := by exact_mod_cast many l a.2.2.1.1
  refine (mul_le_mul_of_nonneg_right v (by positivity)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (WideChoice.cover l s) (by positivity)

structure Room (x : Work F) (k : ℕ) (σ t : ℝ) : Prop where
  paid : amount σ x k ≤ t
  live : 0 < length x k
  high : 2 ≤ σ

namespace Room
variable {t₀ : ℝ} (h : Room x k σ t₀)
include h

theorem panel (U : Grid F) : invoice σ (Trail.panel x k U) ≤ t₀ :=
  (panel_le ..).trans h.paid

theorem stripe (U : Grid F) : invoice σ (Trail.stripe x k U) ≤ t₀ :=
  (stripe_le ..).trans h.paid

theorem rate : WideChoice.tariff σ (length x k) x.span ≤ t₀ :=
  (rate_le σ (Trail.panel x k x.view)).trans (h.panel x.view)

theorem area : (length x k:ℝ)*x.span ≤ t₀ := (WideChoice.cover h.live h.high).trans h.rate

theorem span : (x.span:ℝ) ≤ t₀ :=
  (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.mpr h.live)).trans h.area

theorem width : (x.width:ℝ) ≤ t₀ := (Nat.cast_le.mpr x.wide).trans h.span
theorem size : (x.size:ℝ) ≤ t₀ := (Nat.cast_le.mpr x.long).trans h.span
theorem count : (x.count:ℝ) ≤ t₀ := (Nat.cast_le.mpr x.before.le).trans h.size
theorem len : (length x k:ℝ) ≤ t₀ := (Nat.cast_le.mpr (length_small ..)).trans h.count
theorem dim : (x.d:ℝ) ≤ t₀ := (Nat.cast_le.mpr x.rows).trans h.size
theorem enough : 1 ≤ t₀ := (Nat.one_le_cast.mpr x.pos_size).trans h.size

end Room

end

/-! Prepare grove masks, tops and ordered task handles once. -/
section

namespace Room
variable {t₀ : ℝ} (h : Room x k σ t₀)
include h

theorem row_area : ((rows x k).1:ℝ)*x.width ≤ t₀ :=
  (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr x.wide) (by positivity)).trans
    ((invoice_area (Trail.panel x k x.view) h.live h.high).trans (h.panel _))

theorem col_area : ((cols x k).1:ℝ)*x.d ≤ t₀ :=
  (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr x.rows) (by positivity)).trans
    ((invoice_area (Trail.stripe x k x.view) h.live h.high).trans (h.stripe _))

end Room

abbrev Primer (F : Type) := (ℕ × ℕ × ℕ) × Grove × Mem ℕ × Mem (Op F) × Grid F
abbrev Focus (F : Type) := (Primer F × ℕ) × State F

def primer (x : Work F) : Primer F :=
  ((x.d,x.size,x.span),grove x,(grove x).tops,x.tasks,x.view)

def focus (x : Work F) (k : ℕ) (z : State F) : Focus F := ((primer x,k),z)

theorem paid_primer (a : ι → Work F) :
    Paid F a (fun i => primer (a i)) (Remap.area ∘ a) := by
  have u := Paid.input (F:=F) (a:=a) (T:=Remap.area ∘ a)
  have p := u.fst.seq ((Postorder.Job.paid_shape _).mono (fun _ => Remap.overhead_le _))
  have y := p.seq ((Grove.paid_tops _).mono (fun i => Remap.overhead_le (a i)))
  have d := u.snd.fst.pair ((fixed_size.pair fixed_span).paid a (budget a))
  exact d.pair (p.pair (y.pair ((pay_tasks a).pair (pay_view a))))

end

end NR53.Contacts.Remap.Trail
