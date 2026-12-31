import NR53.TieLabMidFolioTowers
import NR53.PrefixCost
import NR53.SlotRunFixed
import NR53.TieLabRaiseRun
import NR53.RestartTags
import NR53.TieLabFeedFront
import NR53.TieLabMidWitness
import NR53.TieLabMidChallengeResult

/-! Publish the top blocks with all pin and price headers. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle
open Front Phys Phys.Reader Branched Ordinary Phase

section
open Postorder Postorder.Split Contacts.Remap NR53.Repair.Actual.Forest
open Branched.Rescan.Renew Branched.Refill
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}
  {n d p R : ℕ} {labels : Mem ℕ} {out : Raise.Done F}
  {U : I → ℝ} {Q : I → ℕ} {δ t : ℝ}
  {m j : I → ℕ} {o : I → Raise.Done F} {l : I → Mem ℕ}
  {r₀ : I → ℕ} {V : I → Grid F}

section
open Restitch.Slim (fix_size fix_records)

theorem fixed_header :
    Fixed F (fun y : Refill.File F => ((y.width,y.rows),y.blocks y.count)) := by
  have z := Fixed.var (F:=F) (X:=Refill.File F)
  exact ((fix_size z).pair z.fst.fst.fst).pair (z.fst.snd.get (fix_records z))

variable (h : 0 < δ) (g : ∀ i, FormReady (m i) (j i) (o i))
  (f : ∀ i, FormRate δ (m i) (j i) (o i) (U i))
include h g f

theorem paid_deckFrame (l : I → Mem ℕ) :
    Paid F (fun i => ((m i,j i),l i,o i))
      (fun i => (Restart.board (folio (m i) (j i) (l i) (o i)) (fun _ => 0),
        (folio (m i) (j i) (l i) (o i)).fees)) U := by
  have t : Budget U := fun i => (f i).min h
  let x := fun i => ((m i,j i),l i,o i)
  have u := (paid_stations h g f l).fst.thenFixed fixed_header t
  have w := paid_fees h g f l
  have b := (Fixed.lit (0:F)).empty.paid x t
  exact (u.fst.pair (w.fst.pair (u.snd.pair b))).pair w.snd

end

/-! Combine the rebuilt dictionary with the actual returned probe matrix. -/
section
variable (h : 0 < δ) (g : ∀ i, FormReady (m i) (j i) (o i))
  (f : ∀ i, FormRate δ (m i) (j i) (o i) (U i))

include h g f

theorem paced_discharge (l : I → Mem ℕ) (r₀ : I → ℕ) (V : I → Grid F)
    (v : ∀ i, logFactor (o i).2.2.1.1 ≤ Q i) :
    Paced F (fun i => (((m i,j i),l i,o i),r₀ i,V i))
      (fun i => discharge (m i) (j i) (l i) (o i) (r₀ i) (V i)) U Q := by
  have t : Budget U := fun i => (f i).min h
  let z := fun i => (((m i,j i),l i,o i),r₀ i,V i)
  have u := Paced.input (F:=F) (a:=z) (T:=U) (Q:=Q)
  have a := u.fst.seq ((paid_deckFrame h g f l).paced Q)
  have b := u.fst.seq (paced_towers h g f l v)
  have w := (u.fst.fst.pair u.fst.snd.snd).seq ((paid_walls h g f).paced Q)
  have s := (Fixed.int (F:=F) (X:=Preparing F × ℕ × Grid F) 0).pair ((Fixed.num 0).pair (Fixed.num 0).empty)
  exact ((((a.pair ((s.paid z t).paced Q)).pair u.snd).pair b).pair w)

end

/-! Read singleton prices by one accumulated charge per axis. -/
theorem paid_statement (a : I → Cabinet F) (h : Budget U) (t : ∀ i, (m i:ℝ) ≤ U i) :
    Paid F (fun i => (m i,a i)) (fun i => statement (m i) (a i)) U := by
  have g := Fixed.var (F:=F) (X:=ℕ × Cabinet F)
  have x := Fixed.var (F:=F) (X:=(ℕ × Cabinet F) × ℕ)
  have q := x.fst.snd
  have y := q.fst.fst.fst
  have b := Pile.fixed_cash (q.snd.get x.snd) x.snd
    (y.fst.snd.fst.get x.snd) (y.snd.get x.snd)
  exact g.fst.payTab (.int 0) b _ h t

theorem paid_settled (a : I → Cabinet F) (x : I → Tableau F)
    (h : Budget U) (t : ∀ i, (m i:ℝ) ≤ U i) :
    Paid F (fun i => ((m i,a i),x i))
      (fun i => (a i,settleTable (m i) (a i) (x i))) U :=
  Paid.input.fst.snd.pair (Paid.input.snd.fst.pair
    (Paid.input.fst.seq (paid_statement a h t)))

/-! The rectangular lower solve has exactly its declared number of rows. -/
section
open Phys.Uncut Phys.Uncut.Timeline.Track
variable {s : Raise.Batch F} {a : I → Raise.Batch F} {E : ℕ}
  {issuer : Issuer F} {solver : Sparse.Input F → Sparse.Stage F}

theorem allow (h : Review.Ready s.run) (b : s.run.rows = s.rows) : Raise.Allowed s := by
  refine ⟨h,b,?_,?_⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,q⟩ := h
    change Forest.rowCount s.run.raw = s.rows
    rw [← b,rowCount_eq q.board,Fintype.card_subtype,Review.Data.rows,q.width]
    apply congrArg Finset.card
    ext i
    simp only [Bands.rowSet,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [show s.run.lit i.val = _ from q.board.color i]
  obtain ⟨_,_,_,_,_,_,_,_,_,q⟩ := h
  exact q.board.size.trans q.width.symm

theorem lower_allowed {z : Cabinet F} {x : Tableau F} {cap : ℕ} {v : Addr}
    {old newer : Mem Bool}
    (u : ReadShape n d z x) (g : Duty n z x (batch n d p cap v old newer z x) out) :
    Raise.Allowed (batch n d p cap v old newer z x) := allow g.solve u.rows

/-! Return the local coordinate change from the same computation as the updated tape. -/
def decision (solver : Sparse.Input F → Sparse.Stage F) (s : Raise.Batch F) :=
  (s.done solver,(Review.output solver s.run).2.2)

theorem paced_decision (h : ∀ i, Raise.Allowed (a i))
    (v : Wide.Service issuer δ (Wide.price δ E) logFactor)
    (d : 0 < δ) (u : δ ≤ 1/2) (g : Solves solver) :
    Paced F a (fun i => decision solver (a i))
      (fun i => (a i).charge E) (fun i => (a i).delay) := by
  let T := fun i => (a i).charge E
  let Q := fun i => (a i).delay
  have y := ((Raise.paid_run a E).paced Q).seq
    ((Review.paced (fun i => (h i).ready) v d u g).mono (fun i => (h i).price E))
  have x := Paced.input (F:=F) (a:=a) (T:=T) (Q:=Q)
  have b := (x.snd.snd.fst.pair y.snd.snd).thenPaid
    ((Forest.paid_board _).mono (fun i => (h i).area E))
  exact ((b.pair y.snd.fst).pair y.fst).pair y.snd.snd

/-! Execute the indexed refill and the trial transport on the lower result. -/
section
variable {z : I → Cabinet F} {x : I → Tableau F} {op : I → Sparse.Diagonal F}

theorem paced_retake (h : 0 < δ) (g : ∀ i, ReaderReady (m i) (z i)
      (prior (m i) (z i) (x i)).1 (prior (m i) (z i) (x i)).2)
    (b : ∀ i, ReadShape (m i) (j i) (z i) (x i))
    (w : ∀ i, (o i).2.2.1.1 ≤ 6*j i)
    (t : ∀ i, ReadBill δ (m i) (z i) (x i) (U i))
    (k : ∀ i, migration (m i) (r₀ i) (j i) ≤ U i)
    (s₀ : ∀ i, FormReady (m i) (j i) (o i))
    (f : ∀ i, FormRate δ (m i) (j i) (o i) (U i))
    (v : ∀ i, logFactor (o i).2.2.1.1 ≤ Q i)
    (l : I → Mem ℕ) (V : I → Grid F) (op : I → Sparse.Diagonal F) :
    Paced F (fun i => ((m i,j i),(z i,x i),(l i,r₀ i,V i),(o i,op i)))
      (fun i => retake (m i) (supplement (z i) (r₀ i) (V i)) (x i) (j i)
        (o i) (op i) (l i) (r₀ i)) U Q := by
  let r := fun i => ((m i,j i),(z i,x i),(l i,r₀ i,V i),(o i,op i))
  have a := Paid.input (F:=F) (a:=r) (T:=U)
  have u := a.snd.snd.fst
  have y := a.snd.snd.snd
  have p := ((a.fst.fst.pair u.snd.fst).pair
    ((a.snd.fst.pair y.fst.snd).pair (y.snd.pair u.snd.snd))).seq
      (paid_migration h g b w t k)
  exact (((a.fst.pair (u.fst.pair y.fst)).pair (u.snd.fst.pair p)).paced Q).seq
    (paced_discharge h s₀ f l r₀ _ v)

end

end

end

/-! Read the old origin identifiers from the sparse restart labels. -/
section
open Postorder Postorder.Split Postorder.Split.Pages.Compressed
open Contacts.Remap NR53.Repair.Actual.Forest Branched.Rescan.Renew
open Phys.Reader.Collect.Balance

section
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {z : I → Cabinet F} {x : I → Tableau F} {m : I → ℕ} {U : I → ℝ}
  {δ : ℝ} {n d p : ℕ} {y : Cabinet F} {b : Tableau F}

section
variable {r₀ p₀ j cap₀ : I → ℕ} {old newer : I → Mem Bool}
  {v : I → Addr} {l : I → Answer} {b₀ : I → Depot F}

theorem paid_origins (a : I → Restart.Labels) (h : Restart.Room a U) :
    Paid F a (fun i => tab 0 (a i).size (a i).old) U := by
  let Y := Restart.Labels × Restart.Tags
  have x := Fixed.var (F:=F) (X:=Y)
  have g := Fixed.var (F:=F) (X:=Y × ℕ)
  have l := g.fst.fst.snd
  have q := g.fst.snd
  have w := (q.fst.get g.snd).branch (l.fst.snd.fst.get g.snd)
    ((q.snd.snd.fst.get g.snd).branch (l.snd.fst.get g.snd) g.snd)
  exact (Paid.input.pair (Restart.pay_tags a h)).seq
    (x.fst.fst.fst.payTab (.num 0) w _ h.budget h.n)

theorem paid_roots (u : Budget U)
    (n : ∀ i, ((b₀ i).1.1.1.1.1:ℝ) ≤ U i) (p : ∀ i, (p₀ i:ℝ) ≤ U i)
    (r : ∀ i, (r₀ i:ℝ) ≤ U i) (v : I → Addr) (l : I → Answer) :
    Paid F (fun i => ((r₀ i,p₀ i),b₀ i,v i,l i))
      (fun i => rootsOf (r₀ i) (p₀ i) (b₀ i) (v i) (l i)) U := by
  let a := fun i => places (r₀ i) (p₀ i) (b₀ i) (v i) (l i)
  have x := Paid.input (F:=F) (a:=fun i => ((r₀ i,p₀ i),b₀ i,v i,l i)) (T:=U)
  have q := x.snd.fst.fst.fst.fst
  exact ((q.fst.fst.pair (x.fst.snd.pair x.fst.fst)).pair
    (x.snd.snd.fst.pair (q.snd.fst.pair x.snd.snd.snd.snd))).seq
    (paid_origins a ⟨u,n,p,r⟩)

end

/-! Tabulate transfer intervals for the unchanged job below the horizon. -/
def stageMap (n : ℕ) (z : Cabinet F) (x : Tableau F) :=
  let y := prior n z x
  spansOf y.1.1.2.1 (stageJob n y.1 y.2)

def mapPrice (n : ℕ) (z : Cabinet F) (x : Tableau F) :=
  let a := pressed n z x
  Runs.Short.tapeTime (Observed.layout n a.2.1) a.2.2.1

theorem paid_stage (h : 0 < δ) (g : ∀ i, ReaderReady (m i) (z i)
      (prior (m i) (z i) (x i)).1 (prior (m i) (z i) (x i)).2)
    (t : ∀ i, ReadBill δ (m i) (z i) (x i) (U i))
    (w : ∀ i, (m i:ℝ) ≤ U i) (c : ∀ i, mapPrice (m i) (z i) (x i) ≤ U i) :
    Paid F (fun i => (m i,z i,x i)) (fun i =>
      ((pressed (m i) (z i) (x i)).1,(pressed (m i) (z i) (x i)).2.1,
        stageMap (m i) (z i) (x i))) U := by
  let a := fun i => (m i,z i,x i)
  have b : Budget U := fun i => (t i).min
  have p := Paid.input (F:=F) (a:=a) (T:=U)
  have y := p.snd.seq (paid_pressed h g t)
  have r := (p.fst.pair y.snd.fst).seq (Observed.paid_layout b w (fun i => (pressed (m i) (z i) (x i)).2.1))
  have u := (r.pair y.snd.snd).seq ((Refill.Fast.paid_spans _).mono c)
  exact y.fst.pair (y.snd.fst.pair u)

/-! Package the observed keys and lower matrix in one call. -/
section
variable {r₀ p₀ j cap₀ : I → ℕ} {old newer : I → Mem Bool}
  {v : I → Addr} {l : I → Answer} {b₀ : I → Depot F}

theorem paid_batch (h : 0 < δ) (g : ∀ i, ReaderReady (m i) (z i)
      (prior (m i) (z i) (x i)).1 (prior (m i) (z i) (x i)).2)
    (t : ∀ i, ReadBill δ (m i) (z i) (x i) (U i))
    (w : ∀ i, (m i:ℝ) ≤ U i) (c : ∀ i, mapPrice (m i) (z i) (x i) ≤ U i)
    (j p₀ cap₀ : I → ℕ) (v : I → Addr) (old newer : I → Mem Bool) :
    Paid F (fun i => (((m i,j i),p₀ i,cap₀ i),(v i,old i,newer i),z i,x i))
      (fun i => batch (m i) (j i) (p₀ i) (cap₀ i) (v i) (old i) (newer i) (z i) (x i)) U := by
  let a := fun i => (((m i,j i),p₀ i,cap₀ i),(v i,old i,newer i),z i,x i)
  have p := Paid.input (F:=F) (a:=a) (T:=U)
  have y := (p.fst.fst.fst.pair p.snd.snd).seq (paid_stage h g t w c)
  have q := p.snd.fst
  have r := (q.fst.pair (q.snd.fst.pair (q.snd.snd.pair y.fst.snd))).pair
    p.snd.snd.fst.fst.fst.fst.fst.snd.fst
  exact p.fst.pair (r.pair (y.fst.fst.pair y.snd))

end

end

/-! Charge the reduced scan and all parallel upward passes. -/
section
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {z : I → Cabinet F} {x : I → Tableau F} {m : I → ℕ} {U : I → ℝ}
  {δ : ℝ} {n d p : ℕ}
open Phys.Uncut Phys.Uncut.Timeline.Track
variable {s : Raise.Batch F} {a : I → Raise.Batch F} {E : ℕ}
  {issuer : Issuer F} {solver : Sparse.Input F → Sparse.Stage F}
variable {η : ℝ} {T : ℕ} {t : ℝ} {q : ℕ} {Q : I → ℕ}
  {t₀ : I → ℕ} {α : I → Pencil F} {L : I → Mem ℕ}
  {a₀ : Pencil F} {labels : Mem ℕ} {c₀ : Cabinet F} {x₀ : Tableau F}

def climbCost (n d T : ℕ) : ℝ :=
  (((2*T:ℕ):ℝ)+1)*(((T:ℝ)+1)*(((n:ℝ)+1)*((d:ℝ)+1)+((n:ℝ)+1)*(((2*T:ℕ):ℝ)+1)))

structure Expenses (δ : ℝ) (E n T : ℕ) (a₀ : Pencil F) (x₀ : Tableau F)
    (s : Raise.Batch F) (out : Raise.Done F) (t : ℝ) (q : ℕ) : Prop where
  first : ReadBill δ n a₀.cabinet x₀ t
  tape : mapPrice n a₀.cabinet x₀ ≤ t
  lower : s.charge E ≤ t
  delay : s.delay ≤ q
  passing : migration n (2*T) s.rows ≤ t
  body : FormRate δ n s.rows out t
  height : logFactor out.2.2.1.1 ≤ q
  ascent : climbCost n s.rows T ≤ t

theorem Expenses.budget {out : Raise.Done F}
    (e : Expenses δ E n T a₀ x₀ s out t q) : 1 ≤ t := e.first.min

theorem Expenses.width {out : Raise.Done F}
    (e : Expenses δ E n T a₀ x₀ s out t q) (h : 0 < δ) : (n:ℝ) ≤ t := e.body.width h

/-! Combine the chosen lower solution with its own retained transfer map. -/
section
variable (b : ∀ i, ReadShape (m i) (a i).rows (α i).cabinet (x i))
  (w : ∀ i, Duty (m i) (α i).cabinet (x i) (a i) ((a i).done solver))
  (k : ∀ i, Raise.Allowed (a i))
  (e : ∀ i, Expenses δ E (m i) (t₀ i) (α i) (x i) (a i) ((a i).done solver) (U i) (Q i))
  (h : 0 < δ) (v : Wide.Service issuer η (Wide.price η E) logFactor)
  (d₀ : 0 < η) (u : η ≤ 1/2) (g : Solves solver)

section

abbrev Docket (F : Type) := (ℕ × ℕ) × (Pencil F × Tableau F) × Mem ℕ × Raise.Batch F

def parcel (n T : ℕ) (a₀ : Pencil F) (x₀ : Tableau F) (labels : Mem ℕ)
    (s : Raise.Batch F) : Docket F :=
  ((n,T),(a₀,x₀),labels,s)

include b w e h in
theorem paced_rebuild (L : I → Mem ℕ) :
    Paced F (fun i => (parcel (m i) (t₀ i) (α i) (x i) (L i) (a i),decision solver (a i)))
      (fun i => workplace solver (m i) (α i).cabinet (x i) (a i)
        (L i) (2*t₀ i) (α i).trials) U Q := by
  let r := fun i => (parcel (m i) (t₀ i) (α i) (x i) (L i) (a i),decision solver (a i))
  have j := Paid.input (F:=F) (a:=r) (T:=U)
  have f := j.fst.snd.fst.fst
  have a₁ : Budget U := fun i => (e i).budget
  have y := j.fst.fst.fst.pair j.fst.snd.snd.snd.fst.fst.snd
  have z₁ := (f.thenFixed (Pencil.fixed_cabinet Fixed.var) a₁).pair j.fst.snd.fst.snd
  have q₁ := j.fst.fst.snd.thenFixed ((Fixed.num 2).times Fixed.var) a₁
  have q₂ := j.fst.snd.snd.fst.pair (q₁.pair f.snd.snd.snd)
  exact ((y.pair (z₁.pair (q₂.pair j.snd))).paced Q).seq
    (paced_retake h (fun i => (w i).reader) b (fun i => (w i).pages)
      (fun i => (e i).first) (fun i => (e i).passing) (fun i => (w i).status)
      (fun i => (e i).body) (fun i => (e i).height) L (fun i => (α i).trials)
      (fun i => (decision solver (a i)).2))

end

/-! Read the scratch frame and settle dual prices after the last upward pass. -/
section

include b w k e h v d₀ u g in
theorem paced_rollback (L : I → Mem ℕ) :
    Paced F (fun i => parcel (m i) (t₀ i) (α i) (x i) (L i) (a i))
      (fun i => (rollback solver (m i) (α i) (x i) (a i) (L i) (t₀ i),
        ((a i).done solver).1)) U Q := by
  let r := fun i => parcel (m i) (t₀ i) (α i) (x i) (L i) (a i)
  have t : Budget U := fun i => (e i).budget
  have p := Paced.input (F:=F) (a:=r) (T:=U) (Q:=Q)
  have y := p.snd.snd.snd.seq
    (((paced_decision k v d₀ u g).mono (fun i => (e i).lower)).cap (fun i => (e i).delay))
  have j := (p.pair y).seq (paced_rebuild b w e h L)
  have q₁ := p.fst.snd.thenFixed ((Fixed.num 2).times Fixed.var) t
  have q₂ := p.fst.snd.pair p.snd.fst.fst.snd.snd.fst
  have q₃ := j.pair (q₁.pair q₂)
  exact (q₃.thenPaid ((paid_rewind _).mono (fun i => (e i).ascent))).pair y.fst.fst

include b w k e h v d₀ u g in
theorem paced_restoration (L : I → Mem ℕ) :
    Paced F (fun i => parcel (m i) (t₀ i) (α i) (x i) (L i) (a i))
      (fun i => restoration solver (m i) (α i) (x i) (a i) (L i) (t₀ i)) U Q := by
  let r := fun i => parcel (m i) (t₀ i) (α i) (x i) (L i) (a i)
  have p := Paced.input (F:=F) (a:=r) (T:=U) (Q:=Q)
  have y := paced_rollback b w k e h v d₀ u g L
  exact ((p.fst.fst.pair y.fst.fst).pair y.snd).thenPaid
    (paid_settled _ _ (fun i => (e i).budget) (fun i => (e i).width h))

end

end

/-! Identify the concrete request and its certified fees. -/
section
variable {r₀ p₀ j cap₀ : I → ℕ} {old newer : I → Mem Bool}
  {v : I → Addr} {l : I → Answer} {b₀ : I → Depot F}
variable {r cap : ℕ} {D : Depot F} {v₀ : Addr} {answer : Answer}
  {Y : Cabinet F × Tableau F} {mark newer₀ : Mem Bool}

abbrev Dispatch (F : Type) :=
  (ℕ × ℕ) × (ℕ × ℕ) × (Mem Bool × Mem Bool) × Depot F × Addr × Answer × Tableau F

def send (r p T cap : ℕ) (old newer : Mem Bool) (D : Depot F) (v : Addr)
    (l : Answer) (x : Tableau F) : Dispatch F :=
  ((r,p),(T,cap),(old,newer),D,v,l,x)

structure Invoice (δ : ℝ) (E r p n d T : ℕ) (z : Cabinet F) (x : Tableau F)
    (a₀ : Pencil F) (s : Raise.Batch F) (out : Raise.Done F)
    (y : Cabinet F × Tableau F) (t : ℝ) (q : ℕ) : Prop where
  checked : Certified n d T z x a₀ s out y
  ranks : (r:ℝ) ≤ t
  pairs : (p:ℝ) ≤ t
  descent : Pencil.passCost n T ≤ t
  mid : Expenses δ E n T a₀ x s out t q
  last : ReadBill δ n y.1 y.2 t

def Bill (solver : Sparse.Input F → Sparse.Stage F) (δ : ℝ)
    (E r p T cap : ℕ) (old newer : Mem Bool) (D : Depot F) (v : Addr)
    (l : Answer) (x : Tableau F) (t : ℝ) (q : ℕ) :=
  let z := start D 0
  let a₀ := Pencil.passes z T T
  let s := lowerBatch p cap old newer D v x a₀
  let y := witnessed solver r p T cap old newer D v l x
  Invoice δ E r p D.1.1.1.1.1 D.1.1.1.1.2 T z x a₀ s (s.done solver) y t q

def pending (r p T cap : ℕ) (old newer : Mem Bool) (D : Depot F) (v : Addr)
    (l : Answer) (x : Tableau F) :=
  let a₀ := Pencil.passes (start D 0) T T
  parcel D.1.1.1.1.1 T a₀ x (rootsOf r p D v l) (lowerBatch p cap old newer D v x a₀)

end

end

end

end NR53.Repair.Actual.Middle
