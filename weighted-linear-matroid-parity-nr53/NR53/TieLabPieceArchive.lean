import NR53.TieLabPieceSigns
import NR53.FlipFixed
import NR53.PrintSync

/-! Restore the global archive and all unit axes once the local output segments have been placed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Forest
open Matrix Finset Skew Wedge Phys Front Classical Branched
open Wedge.Spin Phys.Reader Wedge.Spin.Crop
open scoped symmDiff
variable {F Y : Type} [Field F] [DecidableEq F] {n r p h : ℕ}
  {A : Mat F r p} {S T : Selection r} {L : Prices r h}
  {U V : Selection p} {w : Fin p → ℤ} {a : Layout p S n}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {K J C B D G H₀ : Matrix (Fin n) (Fin n) F}
  {π P Q σ : Fin n → ℤ} {g : Fin n → Y} {W : Set (Fin n)}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {α β γ : Spin.Structure (Fin n)} {r₀ : Bool} {κ : Replace.Packet F}
  {O R : Form F (Fin n → F)} {P₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
open Retie
variable [NeZero n]
variable {X Y₀ Z₀ : Set (Fin n)} {G' K' D' C' : Matrix (Fin n) (Fin n) F}
  {E₀ E₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α' β' : Spin.Structure (Fin n)}
variable {m : ℕ} [NeZero m] {e : Fin m ↪ Fin n}
  {k₀ j₀ : Fin m} {D₀ K₀ G₀ : Matrix (Fin m) (Fin m) F}
  {Q₀ R₀ : Form F (Fin m → F)}
  {T₀ T₁ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {η ζ : Spin.Structure (Fin m)}
variable {V₀ : Selection p} {τ₀ : Reprice.Task (↥V₀) m}
  {π₀ P₁ Q₁ σ₀ : Fin m → ℤ} {n₀ : ℕ} {κ₀ : Replace.Packet F}
  {Y₁ : FamilyOut F (Fin m)} {x₀ : Refill.File F}
open Gauge Observed Branched.Refill Phys.Uncut Phys.Uncut.Timeline.Track
variable {x : Sparse.Input F} {y : Sparse.Stage F} {init π' : Fin n → ℤ} {c b : ℕ}
  {issuer : Issuer F} {δ : ℝ} {solver : Sparse.Input F → Sparse.Stage F}
open Phys.Reader.Collect.ByOwner
variable {op op' : Sparse.Diagonal F} {κ' : Replace.Packet F} {d k₁ k₂ l o : ℕ}
  {P' Q' σ' : Fin n → ℤ} {P₁' : FamilyOut F (Fin n)}
variable {f : ℕ → ℕ} {z : ℤ}
  {X₀ X₁ : Tableau F} {side : Fin n → Bool}

structure Assembled (a : Layout p S n) (β : Spin.Structure (Fin n)) (Q σ π' : Fin n → ℤ)
    (κ' : Replace.Packet F) (J : Matrix (Fin n) (Fin n) F) : Prop where
  sites : Aligned a β
  same : β.uniform σ
  other : ∀ i ∉ β.zone, Q i = π' i
  count : κ'.1 = β.nodes
  stored : ∃ U B O, Kept (orderTag n κ').Known true 0 β π' Q σ U B ∧
    Legal Q σ O ∧ Spin.Blank β O ∧ physical (forestForm O B) = J

theorem Record.assemble (g : Record a α A₀ P σ init κ 0 π' κ' 0 κ'.1 op)
    (h : Aligned a α) (s : Twin a σ) (odd : ∀ i, σ i % 2 = 1)
    (external : ∀ i ∉ α.zone, P i = π' i ∧ op i.val = (i.val,1,0))
    (v : Legal P σ O) (b : Spin.Blank α O) (raw : physical (forestForm O A₀) = J) :
    ∃ β Q G, BasisMove a G ∧ (∀ i, Line op G i) ∧
      Assembled a β Q σ π' κ' (transport G J) := by
  obtain ⟨β,U,A₁,Q,G,D,R,t,y,k,e,l⟩ := g.issued
  let W := fun i => if i ∈ α.zone then Q i else P i
  obtain ⟨t',z⟩ := y.renew (Q':=W) t odd (fun _ m => (ite_eq_left m).symm)
  have outside (i) (m : i ∉ α.zone) : P i = W i := (ite_eq_right m).symm
  obtain ⟨r,u,w⟩ := z.attach outside v b
  rw [raw] at w
  have area := z.move.size.trans h.zone
  refine ⟨β,W,G,z.gauge,?_,⟨area,e⟩,uniform s area.subset e,?_,k.symm,U,A₁,_,t',r,u,w⟩
  · intro i
    by_cases m : i ∈ α.zone
    · exact l i m
    exact (Line.self (external _ m).2).unchanged
      (funext (fun _ => (z.localGauge.outer (.inl m)).symm))
  rw [z.move.size]
  exact fun i m => (outside _ m).symm.trans (external _ m).1

theorem Record.duration_le (g : Record a α A₀ P σ init κ 0 π' κ' 0 κ'.1 op)
    (t : κ.1 = α.nodes) (u : ∀ i ∉ α.zone, π' i = init i) (i : Fin n) :
    |π' i - init i| + (spanAt κ' i.val : ℤ) ≤ (spanAt κ i.val : ℤ) := by
  rw [← duration_all,← duration_all]
  by_cases b : i ∈ α.zone
  · rw [t];exact g.length i b
  obtain ⟨β,_,_,_,_,_,_,v,y,w,_⟩ := g.issued
  have f := duration_off v (i:=i) (by rw [y.move.size];exact b)
  rw [w] at f
  simp [u _ b,f]

/-! Update every affected entry from exactly the four corners of the two original pair gauges. -/
section
open Phase
variable {book : Flip.Board F} {fees : Mem ℤ} {rows : ℕ}
  {v₀ : Addr} {mask : Ordinary.Answer} {ι : Type*} {time : ι → ℝ}

def entry (op : Sparse.Diagonal F) (book : Flip.Board F) (i j : ℕ) :=
  (op i).2.1 * ((op j).2.1 * Flip.cell book i j + (op j).2.2 * Flip.cell book i (op j).1) +
  (op i).2.2 * ((op j).2.1 * Flip.cell book (op i).1 j +
    (op j).2.2 * Flip.cell book (op i).1 (op j).1)

def shiftedRows (book : Flip.Board F) (op : Sparse.Diagonal F) (ids : Ids) :=
  rectangle ids.1 book.1 (fun i => entry op book (ids.2 i))

def board (book : Flip.Board F) (op : Sparse.Diagonal F) : Flip.Board F :=
  let ids := enumerate book.2.1 book.1
  (book.1,book.2.1,Flip.writeRows ids.2 (shiftedRows book op ids) ids.1)

theorem entry_at (e : Flip.Encodes book J side) (h : ∀ i, Line op G i) (i j : Fin n) :
    entry op book i.val j.val = transport G J i j := by
  unfold Line at h
  choose μ s t using h
  let u := fun i : Fin n => (op i.val).2
  have f : G = byPair μ u := by ext i j;exact t i j
  simp only [entry,s i,s j,e.read,f,Sparse.congruence,u]

theorem board_correct (e : Flip.Encodes book J side) (h : ∀ i, Line op G i)
    (t : Twin a (Branched.signs side)) (b : BasisMove a G) :
    Flip.Encodes (board book op) (transport G J) side := by
  refine ⟨e.size,e.color,?_,transport_alt _ e.alt,graded t b e.graded⟩
  intro i j z
  have m := enumerate_spec book.2.1 book.1
  obtain ⟨k,r,v⟩ := m.all i.val (i.isLt.trans_eq e.size.symm) ((e.color i).trans z)
  have g := Flip.writes (shiftedRows book op (enumerate book.2.1 book.1)) m.inject k r
  rw [v] at g
  exact (congrFun g j.val).trans ((rectangle_in (fun i =>
    entry op book ((enumerate book.2.1 book.1).2 i)) r (j.isLt.trans_eq e.size.symm)).trans
    (by rw [v];exact entry_at e h i j))

/-! The raw external gauge update visits every stored row and axis once. -/
theorem fixed_entry {Z : Type} {u : Z → Sparse.Diagonal F}
    {x : Z → Flip.Board F} {i j : Z → ℕ}
    (v : Fixed F u) (a : Fixed F x) (g : Fixed F i) (h : Fixed F j) :
    Fixed F (fun z => entry (u z) (x z) (i z) (j z)) := by
  have l := v.get g
  have r := v.get h
  exact (l.snd.fst.mul ((r.snd.fst.mul (Flip.fixed_cell a g h)).add
    (r.snd.snd.mul (Flip.fixed_cell a g r.fst)))).add
    (l.snd.snd.mul ((r.snd.fst.mul (Flip.fixed_cell a l.fst h)).add
      (r.snd.snd.mul (Flip.fixed_cell a l.fst r.fst))))

def rowCount (book : Flip.Board F) := (enumerate book.2.1 book.1).1

theorem rowCount_eq (e : Flip.Encodes book J side) :
    rowCount book = Fintype.card {i // side i = true} := by
  unfold rowCount
  rw [e.size]
  let d := Flip.ident (P:=fun i => side i = true)
    (enumerate_spec book.2.1 n) (fun i => by rw [e.color])
  simpa using Fintype.card_congr d

abbrev BoardArg (F : Type) := Flip.Board F × Sparse.Diagonal F

theorem paid_board (a : ι → BoardArg F) :
    Paid F a (fun i => board (a i).1 (a i).2)
      (fun i => Sparse.areaCost (a i).1.1 (rowCount (a i).1)) := by
  let T := fun i => Sparse.areaCost (a i).1.1 (rowCount (a i).1)
  have l (i : ι) := Sparse.area_room (a i).1.1 (rowCount (a i).1)
  have b : Budget T := fun i => (l i).1
  have x := Fixed.var (F:=F) (X:=BoardArg F)
  have y := Fixed.var (F:=F) (X:=BoardArg F × ℕ)
  have p := Paid.input (F:=F) (a:=a) (T:=T)
  have r := Fixed.enumerate x.fst.fst (y.fst.fst.snd.fst.get y.snd) a b
    (fun i => (l i).2.1)
  have u := Fixed.var (F:=F) (X:=BoardArg F × Ids)
  have z := Fixed.var (F:=F) (X:=((BoardArg F × Ids) × ℕ) × ℕ)
  have c := z.fst.fst
  have t := fixed_entry c.fst.snd c.fst.fst (c.snd.snd.get z.fst.snd) z.snd
  have g : Paid F a (fun i => shiftedRows (a i).1 (a i).2
      (enumerate (a i).1.2.1 (a i).1.1)) T :=
    (p.pair r).seq (Fixed.payRect u.snd.fst u.fst.fst.fst t _ b
      (fun i => ⟨(l i).2.2.1,(l i).2.1,(l i).2.2.2⟩))
  exact p.fst.fst.pair (p.fst.snd.fst.pair
    ((r.pair g).seq (Flip.paid_write _ b (fun i => (l i).2.2.1))))

/-! Combine all local repricing runs into a new full physical board and a clean archive with the raised costs. -/
section
variable {w' : Fin p → ℤ}

theorem Assembled.archived (v : Assembled a β Q (shades n X₀) (fun i => fees i.val) κ' J)
    (u : Flip.Encodes (board X₀.1 op) J side) :
    Archived a β Q (board X₀.1 op,fees) true κ' := by
  obtain ⟨Y,B,O,h,l,b,t⟩ := v.stored
  exact ⟨v.sites,v.same,v.other,v.count,Y,B,O,h,l,b,t.trans (same_board
    (x:=(board X₀.1 op,fees)) u).symm⟩

theorem Partitioned.archived
    (g : Partitioned a solver κ (readable n X₀) (fun i => X₀.2 i.val) (shades n X₀)
      init (fun i => fees i.val) κ' op f α 0)
    (issuer : Issuer F) (q : Solves solver) (m : Monotone f) (f₀ : f 0 = 0)
    (f₁ : f κ.1 = κ'.1)
    (old : Archived a α P X₀ true κ)
    (h : Branched.Holds A w L U S a rows v₀ mask X₀) (t : Twin a (shades n X₀))
    (rise : ∀ i, X₀.2 i.val ≤ init i) (v : Rates a U w' L init)
    (same : ∀ i ∉ α.zone, X₀.2 i.val = init i ∧ fees i.val = init i ∧
      op i.val = (i.val,1,0)) :
    Branched.Holds A w' L U S a rows v₀ mask (board X₀.1 op,fees) ∧
      (∃ β Q, Archived a β Q (board X₀.1 op,fees) true κ') ∧
      ∀ i : Fin n, |fees i.val - init i| + (spanAt κ' i.val : ℤ) ≤ (spanAt κ i.val : ℤ) := by
  obtain ⟨Y,B,O,k,r,b,j⟩ := old.stored
  have odd := Branched.sign_odd (fun i : Fin n => X₀.1.2.1 i.val)
  have u := rawAt k.taped.built (O:=O) b
  rw [j] at u
  have z := g.record issuer q m k u old.sites.closed odd (fun i _ => rise i)
  rw [offsetSize,zero_add,← old.length,f₁,f₀,Nat.sub_zero] at z
  have y (i) (b : i ∉ α.zone) := (same i b).2.1
  have outside (i) (b : i ∉ α.zone) : P i = fees i.val ∧ op i.val = (i.val,1,0) :=
    ⟨(old.other i b).trans ((same i b).1.trans (y i b).symm),(same i b).2.2⟩
  obtain ⟨β,Q,G,p,d,e⟩ := z.assemble old.sites t odd outside r b j
  obtain ⟨C,side,base,board₀,size⟩ := h.form
  rw [same_board board₀] at e
  have l : Twin a (Branched.signs side) := by
    have c : (fun i : Fin n => X₀.1.2.1 i.val) = side := funext board₀.color
    rw [shades,c] at t;exact t
  have x := board_correct board₀ d l p
  exact ⟨⟨h.names,h.mask,⟨_,_,p.base base,x,size⟩,charged v old.sites z.fees y⟩,
    ⟨β,Q,e.archived x⟩,z.duration_le old.length y⟩

end

end

end NR53.Repair.Actual.Forest
