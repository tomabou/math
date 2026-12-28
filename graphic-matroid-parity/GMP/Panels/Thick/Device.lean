import GMP.Panels.Thick.Pairing

/-!
# Exact corrected entries, including their scalar charges

A request obtains both short coordinates, reads the current ranks of
their permanent tokens and evaluates two mixed products. The joint
proof covers either value of the full-offset flag. The last theorem
provides a single uniform device for all input dimensions.
-/

namespace GMP.Panels.Thick.Joint

open GMP.Panels.FrozenChart GMP.Panels.Thick.Correct
open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff
open GMP.Plugs GMP.Cost GMP.Rays GMP.Reduction.ArrayCode GMP.Queries
open GMP.Near.Fixed GMP.Panels.Thick.Navigation GMP.Panels.Thick.Measure
open GMP.Contact GMP.Near.Micro

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B : h.Bag}
  {C E X Y : SignalSpace n m} {L : Library} {c c₁ c₂ : h.Terminal} {J : h.Peak}
  {rot σ : ℕ → ℕ} {P : Tour.Points} {V : Edition} {D₀ : Navigation.Atlas}
  {W E₀ : Type} {reader : E₀ → Digit} {e₀ : E₀} {p₀ : ℕ}
  {e : h.Badge} {flag b g₁ : Bool} {z₁ z₂ : Plugs.Units} {t₁ : Rays.Couple}
  {o o₁ o₂ : Option h.Peak}

attribute [local irreducible] FrozenChart.pack FrozenChart.charts

variable {I J₁ : Item} {H : Record}

abbrev Request (W : Type) := Body W × Axis.Face × Axis.Face
def phase (z : Request W) := slices z.1.2.1
def make (z : Request W) : Record :=
  (item (z.1,false,z.2.1), item (z.1,true,z.2.2))

theorem askLeft (X : Type) :
    Move Bit (fun z : X × Axis.Face × Axis.Face => (z.2.2,z.1,false,z.2.1)) := by
  certify_cost
theorem askRight (X : Type) :
    Move Bit (fun z : X × Axis.Face × Axis.Face => (z.2.1,z.1,true,z.2.2)) := by
  certify_cost
theorem undoLeft (X : Type) :
    Move Bit (fun z : Axis.Face × X × Thick.Query => (z.2.1,z.2.2.2,z.1)) := by
  certify_cost
theorem undoRight (X : Type) :
    Move Bit (fun z : Axis.Face × X × Thick.Query => (z.2.1,z.1,z.2.2.2)) := by
  certify_cost

def makeCode : Code (phase (W := W)) make := by
  let l := (itemCode (W := W)).refocus (u := phase (W := W))
    (front := fun z => (z.2.2,z.1,false,z.2.1))
    (rear := fun z => (z.2.1,z.2.2.2,z.1))
    (askLeft _) (undoLeft _) (fun _ => rfl) (fun _ => le_rfl)
  let r := (itemCode (W := W)).refocus (u := phase (W := W))
    (front := fun z => (z.2.1,z.1,true,z.2.2))
    (rear := fun z => (z.2.1,z.1,z.2.2.2))
    (askRight _) (undoRight _) (fun _ => rfl) (fun _ => le_rfl)
  unfold make
  exact l.both r

def scans : Routine Bit (Request W) (Body W × Record) := strip (makeCode (W := W))

theorem scans_value (z : Request W) : (scans.run z).1 = (z.1,make z) :=
  congrArg (fun y => (z.1,y)) (makeCode.value z)

abbrev Last (W : Type) := Body W × Record × Capture
abbrev Locker (W : Type) :=
  (((ℕ × ℕ) × Tour.Points × Correct.Source) × W) × Navigation.Atlas ×
    (Offering.Roll × Index.Book) × Sparse × Record × Capture

def lastWidth (z : Last W) := depthD z.1.2.1
def focus (b : Bool) (z : Last W) : Locker W × Measure.Joint :=
  ((((z.1.1.1.1.1,z.1.1.1.1.2.1.2,guides z.1),z.1.1.1.2),z.1.1.2,z.1.2.2.1,
       z.1.2.2.2.1,z.2),
    (z.1.2.2.2.2,z.1.2.1,z.2.1.2.1.1.1,home z.1,z.2.1.2.2.1),
    if b then z.2.2.1.2 else z.2.2.1.1)

def restore (z : Locker W × Measure.Joint) : Last W :=
  (((((z.1.1.1.1,(z.2.1.2.2.2.1,z.1.1.1.2.1),z.1.1.1.2.2),z.1.1.2),z.1.2.1),
      z.2.1.2.1,z.1.2.2.1,z.1.2.2.2.1,z.2.1.1),
    z.1.2.2.2.2)

theorem focus_move (b : Bool) : Move Bit (focus (W := W) b) := by
  unfold focus guides home
  cases b
  · simp only [Bool.false_eq_true,ite_false]
    certify_cost
  · simp only [ite_true]
    certify_cost

theorem restore_move : Move Bit (restore (W := W)) := by
  unfold restore
  certify_cost

def appendage (b : Bool) (z : Last W) :=
  addenda (home z.1) z.1.2 z.2.1.2 (if b then z.2.2.1.2 else z.2.2.1.1)

def appendix (b : Bool) : Code (lastWidth (W := W)) (appendage b) := by
  let q := mixed.refocus (u := lastWidth (W := W)) (front := focus (W := W) b)
    (rear := restore (W := W)) (focus_move b) restore_move (fun _ => rfl) (fun _ => le_rfl)
  exact q

section

def score (z : Last W) := compare (home z.1) z.1.2 z.2.1 z.2.2
def finish (z : Last W × Bit × Bit) :=
  Rays.plus (template (z.1.2.1,z.1.2.2,z.2),
    correction (sheet (home z.1.1) z.1.1.2,z.1.2.1))

def finishCode : Formula Bit (finish (W := W)) := by
  unfold finish home sheet
  fixed_formula [Rays.plusCode,templateCode,correctCode]

attribute [local irreducible] template correction addenda

def scoreCode : Code (lastWidth (W := W)) score := by
  let u := (appendix (W := W) false).both (appendix true)
  let q := u.after (finishCode (W := W))
  exact q

def finalRead : Routine Bit (Last W) (Body W × Bit) := strip (scoreCode (W := W))

theorem final_value (z : Last W) : (finalRead.run z).1 = (z.1,score z) :=
  congrArg (fun y => (z.1,y)) (scoreCode.value z)

end

abbrev Check (W E : Type) := (Body W × E) × Axis.Face × Axis.Face
abbrev Mid (W E : Type) := E × Body W × Record

def beginPair : Routine Bit (Check W E₀) (Mid W E₀) where
  run z := Cost.frame scans.run (z.1.2,z.1.1,z.2)
  checked := Checked.input (.comp (.split .swap .arg) .assoc) (.frame scans.checked)

def observe := Rays.twice (Rays.twice (Rays.twice Rays.stamp))
def pending (z : Body W × Record) : Rays.Ask (Four × Four) :=
  (z.1.1.1.1.1.1,z.2.1.2.2,z.2.2.2.2)

theorem show_query : View Bit (pending (W := W)) := by
  unfold pending
  certify_cost

def toReader (z : Mid W E₀) := (z.2,z.1,pending z.2)
def fromReader (z : (Body W × Record) × E₀ × Capture) := (z.2.1,z.1.1,z.1.2,z.2.2)

theorem to_move : Move Bit (toReader (W := W) (E₀ := E₀)) := by
  have store : Move Bit (fun z : Mid W E₀ => (z,pending z.2)) :=
    .save (by certify_cost) (.comp (.snd .arg) show_query)
  have h := (store.comp (.split .swap .arg)).comp .assoc
  exact h

theorem from_move : Move Bit (fromReader (W := W) (E₀ := E₀)) := by
  have p : Move Bit (fun z : (Body W × Record) × E₀ × Capture => ((z.1,z.2.1),z.2.2)) :=
    .unassoc
  have h := ((p.comp (.split .swap .arg)).comp .assoc).comp (.split .arg .assoc)
  exact h

def ranks {reader : E₀ → Digit} (fetch : Tour.RankReader Bit reader) :
    Routine Bit (Mid W E₀) (E₀ × Last W) where
  run z :=
    let t := observe (reader z.1) (pending z.2)
    ((z.1,z.2.1,z.2.2,t.1),t.2)
  checked := by
    have p : Rays.Reads reader observe := (Rays.stamp_checked fetch).twice.twice.twice
    have h := Checked.output (.input (to_move (W := W) (E₀ := E₀)) (.frame p)) from_move
    exact h

def tailPair : Routine Bit (E₀ × Last W) ((Body W × E₀) × Bit) where
  run z := keep (z.2.1,z.1) ((scoreCode (W := W)).run z.2)
  checked := by
    have post : Move Bit (fun z : E₀ × Body W × Bit => ((z.2.1,z.1),z.2.2)) :=
      .comp .unassoc (.split .swap .arg)
    have t := Checked.output (.frame (finalRead (W := W)).checked) post
    exact t

def pair {reader : E₀ → Digit} (fetch : Tour.RankReader Bit reader) :
    EntryRoutine W E₀ :=
  beginPair.pipe ((ranks fetch).pipe tailPair)

def double (x : ℕ) := x+x+2
def questionPrice (d p : ℕ) := double (double (Rays.couplePrice d p))

theorem expose (present : Holds B c I)
    (ports : Tour.ReadsRank (Tour.room n m) p₀ (reader e₀) σ)
    (cost : ∀ z, (Rays.arcCode.run z).2 ≤ d) :
    Rays.Accurate (Rays.twice (Rays.twice Rays.stamp)) (reader e₀) n I.2.2
      (photo σ n I) (double (Rays.couplePrice d p₀)) := by
  obtain ⟨_,_,_,v,_⟩ := present.sent.fresh
  exact (Rays.couple_spec ports present.sent.old.bound cost).twice
    (Rays.couple_spec ports v.bound cost)

theorem ask_both (left : Holds B c₁ I) (right : Holds B c₂ J₁)
    (ports : Tour.ReadsRank (Tour.room n m) p₀ (reader e₀) σ)
    (cost : ∀ z, (Rays.arcCode.run z).2 ≤ d) :
    Rays.Accurate observe (reader e₀) n (I.2.2,J₁.2.2)
      (photo σ n I,photo σ n J₁) (questionPrice d p₀) :=
  (expose left ports cost).twice (expose right ports cost)

def pages (q : Record) (σ : ℕ → ℕ) (n : ℕ) : Capture := (photo σ n q.1,photo σ n q.2)

theorem ranks_ok (fetch : Tour.RankReader Bit reader)
    (left : Holds B c₁ H.1) (right : Holds B c₂ H.2)
    (ports : Tour.ReadsRank (Tour.room n m) p₀ (reader e₀) σ)
    (cost : ∀ z, (Rays.arcCode.run z).2 ≤ d) (w : W) :
    let bank := boxAt h L P w D₀ V
    let u := (ranks fetch).run (e₀,bank,H)
    u.1 = (e₀,bank,H,pages H σ n) ∧ u.2 ≤ questionPrice d p₀ := by
  obtain ⟨eq,t⟩ := ask_both left right ports cost
  exact ⟨congrArg (fun q => (e₀,boxAt h L P w D₀ V,H,q)) eq,t⟩

def ScansAt (W : Type) (a b : ℕ) :=
  ∀ z : Request W, (scans.run z).2 ≤ a * (phase z + 1)^b
def LastAt (W : Type) (a b : ℕ) :=
  ∀ z : Last W, (finalRead.run z).2 ≤ a * (lastWidth z + 1)^b

theorem price_scans (W : Type) : ∃ a b, ScansAt W a b := (makeCode (W := W)).time
theorem price_last (W : Type) : ∃ a b, LastAt W a b := (scoreCode (W := W)).time

theorem price_start {A C : ℕ} (bill : ScansAt W A C) (cert : Authorized false B σ V)
    (w : W) (q : Axis.Face × Axis.Face) (e₀ : E₀) :
    let bank := boxAt h L P w D₀ V
    let start := beginPair.run ((bank,e₀),q)
    start.1 = (e₀,bank,make (bank,q)) ∧ start.2 ≤ scaleTime A C n := by
  let bank := boxAt h L P w D₀ V
  have u : phase (bank,q) = Navigation.depth n := by
    change slices V.1 = _
    rw [cert.configured]
    rfl
  refine ⟨congrArg (fun v => (e₀,v)) (scans_value (bank,q)),?_⟩
  have t := bill (bank,q)
  rw [u] at t
  exact t

theorem price_tail {A C : ℕ} (bill : LastAt W A C) (cert : Authorized false B σ V)
    (w : W) (q : Record) (z : Capture) (e₀ : E₀) :
    let bank := boxAt h L P w D₀ V
    let out := tailPair.run (e₀,bank,q,z)
    out.1 = ((bank,e₀), compare a.rows V q z) ∧ out.2 ≤ scaleTime A C n := by
  let bank := boxAt h L P w D₀ V
  have u : lastWidth (bank,q,z) = Navigation.depth n := by
    change depthD V.1 = _
    rw [cert.configured]
    rfl
  refine ⟨congrArg (fun v => ((bank,e₀),v)) (scoreCode.value (bank,q,z)),?_⟩
  have t := bill (bank,q,z)
  rw [u] at t
  exact t

def accounting (u v x y d p r n : ℕ) :=
  scaleTime u v n + (questionPrice d (Thick.price p r n) + scaleTime x y n + 1) + 1

theorem poly_accounting (u v x y d p r : ℕ) :
    Poly Time.width (accounting u v x y d p r) := by
  have h : Poly Time.width (Thick.price p r) := ⟨p,r,fun _ => le_rfl⟩
  have a : Poly Time.width (fun n => Rays.fee d (Thick.price p r n)) :=
    ((Poly.const _ d).add ((Poly.const _ 2).mul h)).plus 3
  have b := (a.add a).plus 2
  have c := (b.add b).plus 2
  have e := (c.add c).plus 2
  exact ((polyTime u v).add ((e.add (polyTime x y)).plus 1)).plus 1

theorem stitch {X Y Z U : Type} {p : Routine Bit X Y} {q : Routine Bit Y Z}
    {r : Routine Bit Z U} {x : X} {y : Y} {z : Z} {u : U} {a b c : ℕ}
    (e₁ : (p.run x).1 = y) (f₁ : (p.run x).2 ≤ a)
    (e₂ : (q.run y).1 = z) (f₂ : (q.run y).2 ≤ b)
    (e₃ : (r.run z).1 = u) (f₃ : (r.run z).2 ≤ c) :
    let v := (p.pipe (q.pipe r)).run x
    v.1 = u ∧ v.2 ≤ a + (b+c+1) + 1 := by
  dsimp only
  rw [Routine.pipe_val,Routine.pipe_cost,e₁,Routine.pipe_val,Routine.pipe_cost,e₂]
  exact ⟨e₃,Nat.add_le_add_right
    (Nat.add_le_add f₁ (Nat.add_le_add_right (Nat.add_le_add f₂ f₃) _)) _⟩

def WorksAt {reader : E₀ → Digit} (fetch : Tour.RankReader Bit reader)
    (W : Type) (p r : ℕ) (fee : ℕ → ℕ) :=
  ∀ {n m k : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
    {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive} {h : FrozenChart G s t k a}
    {L : Library} {P : Tour.Points} {B : h.Bag} {D : Navigation.Atlas}
    {V : Edition} {e₀ : E₀} {rot rank : ℕ → ℕ} {e f : h.Badge} {u v : Plugs.Units},
    Base h L P → Built h D → Authorized false B rank V →
    Tour.Realizes G B.activeAt rot rank →
    Tour.ReadsRank (Tour.room n m) (Thick.price p r n) (reader e₀) rank →
    Thick.Allowed B false e u → Thick.Allowed B true f v → h.rank e.row = h.rank f.row+1 →
    ∀ w : W,
    let z := (boxAt h L P w D V,e₀)
    let out := (pair fetch).run (z,(e.row.val,u),(f.row.val,v))
    out.1 = (z,B.table (h.upperPort e) (h.lowerPort f)) ∧ out.2 ≤ fee n

attribute [local irreducible] score compare beginPair ranks tailPair make

theorem paid (W : Type) {reader : E₀ → Digit} (fetch : Tour.RankReader Bit reader)
    (p r : ℕ) : ∃ fee, Poly Time.width fee ∧ WorksAt fetch W p r fee := by
  obtain ⟨A,C,first⟩ := price_scans W
  obtain ⟨U,V,last⟩ := price_last W
  obtain ⟨d,price⟩ := Rays.arcCode.bounded
  refine ⟨_,poly_accounting A C U V d p r,?_⟩
  intro n m k G s t a h L P B D Y e₀ rot rank e f u v base kit auth day ports l r next w
  let bank := boxAt h L P w D Y
  let q : Axis.Face × Axis.Face := ((e.row.val,u),(f.row.val,v))
  let H := make (bank,q)
  have left : Holds B (h.upperPort e) H.1 := by
    unfold H make
    exact holds base kit auth l w
  have right : Holds B (h.lowerPort f) H.2 := by
    unfold H make
    exact holds base kit auth r w
  have tie : h.age (h.upperPort e) + h.age (h.lowerPort f) = 2*k+1 := by
    change h.age (h.upper e.row e.actual) + h.age (h.lowerFace f.row f.actual) = _
    rw [h.lower_age]
    have := h.upper_age (l.shape rfl) e.actual
    omega
  have value : compare a.rows Y H (pages H rank n) = B.table (h.upperPort e) (h.lowerPort f) :=
    exact_pair base auth day left right tie
  obtain ⟨i,ci⟩ := price_start (L := L) (P := P) (D₀ := D) first auth w q e₀
  obtain ⟨j,cj⟩ := ranks_ok (H := H) (L := L) (P := P) (D₀ := D) (e₀ := e₀)
    fetch left right ports price w
  obtain ⟨k,ck⟩ := price_tail (L := L) (P := P) (D₀ := D) last auth w H (pages H rank n) e₀
  rw [value] at k
  exact stitch i ci j cj k ck

end GMP.Panels.Thick.Joint

namespace GMP.Panels.Thick

open GMP.Panels.Thick.Correct GMP.Panels.Thick.Navigation GMP.Panels.Thick.Measure
open GMP.Near.Micro GMP.Plugs GMP.Cost GMP.Queries GMP.Graphic GMP.Reduction.ArrayCode

variable {W E₀ : Type}

theorem device (ask : Shelf.Get W) (c : ℕ) {reader : E₀ → GMP.Reduction.ArrayCode.Digit}
    (fetch : Tour.RankReader Bit reader) (p r : ℕ) :
    ∃ F : Device W E₀, Works F ask c reader p r ∧
      Total F F.cost ∧ Signed F ∧ Transparent F := by
  obtain ⟨C,init⟩ := Navigation.start_price W
  obtain ⟨fee,prepPoly,prep⟩ := Measure.preprocess false ask c fetch p r
  obtain ⟨A,j,access⟩ := Correct.uniform W
  obtain ⟨price,readPoly,read⟩ := Joint.paid W fetch p r
  have start := (Poly.const Time.width C).mul ((Poly.param Time.width).plus 1)
  obtain ⟨v,d,total⟩ := ((start.add prepPoly).add (polyTime A j)).add readPoly
  have a₁ (n : ℕ) : C * (Time.width n+1) ≤ Thick.price v d n := by
    apply le_trans _ (total n)
    dsimp only
    omega
  have a₂ (n : ℕ) : fee n ≤ Thick.price v d n := by
    apply le_trans _ (total n)
    dsimp only
    omega
  have a₃ (n : ℕ) : scaleTime A j n ≤ Thick.price v d n := by
    apply le_trans _ (total n)
    dsimp only
    omega
  have a₄ (n : ℕ) : price n ≤ Thick.price v d n := by
    apply le_trans _ (total n)
    dsimp only
    omega
  refine ⟨coupled false ask fetch (Joint.pair fetch) v d,?_,
    coupled_total access a₃,coupled_signed,coupled_transparent⟩
  intro n m k G s t a h L P base w
  constructor
  · exact ⟨_,Navigation.atlas_value base w,Navigation.complete base.size,
      (init base w).trans (Nat.mul_le_mul_right _ (a₁ n))⟩
  · intro B T ℓ D A q e rot rank kit hist rec state day ports
    obtain ⟨V,out,auth,feeV⟩ := prep (e := e) base kit hist rec state day ports w
    rw [show loadFactor false n = 1 from rfl,Nat.mul_one] at feeV
    exact ⟨V,out,auth,feeV.trans (Nat.mul_le_mul_right _ (a₂ n))⟩
  · intro B D V rank b e u kit auth req
    obtain ⟨back,result,bill⟩ := serve access base kit auth req w
    exact ⟨back,result,bill.trans (a₃ n)⟩
  · intro B D V e₀ rot rank e f u v kit auth day ports l r next
    obtain ⟨answer,bill⟩ := read (e₀ := e₀) base kit auth day ports l r next w
    exact ⟨answer,bill.trans (a₄ n)⟩

end GMP.Panels.Thick
