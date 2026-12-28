import GMP.Panels.Thick.NearDevice
import GMP.Mutual.Combined

/-!
# A corrected entry at two consecutive levels

For all but a busy second exit, the two short corrections are separated.
At a busy second exit the first correction is still short, so that two
mixed products suffice. The right-hand dot product in the residual
uses only probes of the two raw names on the left.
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

def sameAt (z : ℕ × ℕ) : Bit := if z.1=0 then 0 else if z.2=z.1 then 1 else 0
def pulse (z : Plugs.Units × Rays.Couple) :=
  Rays.plus
    (Rays.plus (sameAt (z.1.1,z.2.1.2),sameAt (z.1.1,z.2.2.2)),
     Rays.plus (sameAt (z.1.2,z.2.1.2),sameAt (z.1.2,z.2.2.2)))

def sameCode : Formula Bit sameAt := by unfold sameAt; fixed_formula
def pulseCode : Formula Bit pulse := by
  unfold pulse
  fixed_formula [Rays.plusCode,sameCode]

theorem atom_apply (x : Node n m) (E : SignalSpace n m) : atom x ⬝ᵥ E = E x := by
  simp [atom,dotProduct]

theorem dot_same (u : h.Primary i) (j : ℕ) :
    sameAt (i,j) = (unitOf i : SignalSpace n m) ⬝ᵥ unitOf j := by
  rcases u with rfl|⟨x,rfl,_⟩
  · rw [show (unitOf 0 : SignalSpace n m) = 0 from funext unitOf_zero,zero_dotProduct]
    rfl
  rw [show (unitOf (num x) : SignalSpace n m) = atom x from funext (unitOf_name x),
    atom_apply]
  simp [sameAt,(Names.positive x).ne',unitOf]

theorem dot_pulse (shown : h.Shows z₁ C) (now : B.Carries t₁ E) :
    pulse (z₁,t₁) = C ⬝ᵥ E := by
  rw [shown.value,now.value]
  simp only [pulse,Rays.plus,dot_same shown.left,dot_same shown.right,readUnits,
    add_dotProduct,dotProduct_add]
  ac_rfl

abbrev RawSide := Forest × Offering.Roll × Sparse
def sheet (R : Forest) (V : Edition) : RawSide := (R,V.2.1.1,V.2.1.2.1)

def coefficient (z : RawSide × ℕ × Plugs.Units × ℕ) : Bit :=
  let q := listedAt (z.1.2.1,z.1.2.2,z.2.2.2)
  if z.2.2.2=0 then 0 else
    if q.2.2.1.1.1=z.2.1 then readRaw (z.1.1,z.2.2.1,z.2.2.2,0) else 0
def interaction (z : RawSide × ℕ × Plugs.Units × Plugs.Units) :=
  Rays.plus (coefficient (z.1,z.2.1,z.2.2.2,z.2.2.1.1),
    coefficient (z.1,z.2.1,z.2.2.2,z.2.2.1.2))

def coeffCode : Formula Bit coefficient := by
  unfold coefficient
  fixed_formula [listedFormula,rawCode]

def interactCode : Formula Bit interaction := by
  unfold interaction
  fixed_formula [Rays.plusCode,coeffCode]

theorem one_unit (v : h.Primary i) :
    h.Shows (i,0) (unitOf i) := by
  refine ⟨v,.inl rfl,?_⟩
  change unitOf i = unitOf i + (unitOf 0 : SignalSpace n m)
  rw [show (unitOf 0 : SignalSpace n m) = 0 from funext unitOf_zero,add_zero]

theorem coefficient_eq (cert : Authorized flag B σ V) (busy : 0 < B.count (.inl J))
    (raw : h.Shows z₂ C) (leg : h.Primary i) :
    coefficient (sheet a.rows V,h.topID J,z₂,i) =
      (unitOf i : SignalSpace n m) ⬝ᵥ against B J C := by
  rcases leg with rfl|⟨x,rfl,hx⟩
  · rw [show (unitOf 0 : SignalSpace n m) = 0 from funext unitOf_zero,zero_dotProduct]
    rfl
  have u : h.Primary (num x) := .inr ⟨_,rfl,hx⟩
  change (if num x=0 then (0:Bit) else
    if Index.owner (Index.listed V.2.1.1 V.2.1.2.1 (num x)) = h.topID J
      then Correct.raw a.rows z₂ (num x,0) else 0) = _
  rw [ite_eq_right_iff.mpr (fun neq => ((Names.positive x).ne' neq).elim)]
  rw [cert.book,raw_eq raw (one_unit u),Matrix.dotProduct_mulVec,dotProduct_comm,
    show (unitOf (num x) : SignalSpace n m) = atom x from funext (unitOf_name x),
    atom_apply,atom_apply]
  have members := cert.ready.printed
  unfold against
  apply if_congr _ rfl rfl
  exact ⟨Index.belongsTo members,fun inside => (Index.byName members busy inside).1⟩

theorem interaction_eq (cert : Authorized flag B σ V) (busy : 0 < B.count (.inl J))
    (left : h.Shows z₁ E) (right : h.Shows z₂ C) :
    interaction (sheet a.rows V,h.topID J,z₁,z₂) = E ⬝ᵥ against B J C := by
  rw [left.value]
  unfold interaction Rays.plus
  exact (congrArg₂ (· + ·) (coefficient_eq cert busy right left.left)
    (coefficient_eq cert busy right left.right)).trans (add_dotProduct _ _ _).symm

abbrev Item := (Mark × Bool) × Plugs.Units × Four
abbrev Frame := Rays.Print × Rays.Print
abbrev Record := Item × Item
abbrev Capture := Frame × Frame

def classify (z : Prompt W) := ((markFor z).1,takesAll z)
def item (z : Prompt W) : Item := (classify z,z.2.2.2,bulletin z)
def photo (σ : ℕ → ℕ) (n : ℕ) (q : Item) : Frame :=
  (images σ n q.2.2.1,images σ n q.2.2.2)

structure Holds (B : h.Bag) (c : h.Terminal) (q : Item) : Prop where
  raw : h.Shows q.2.1 (h.stencil c)
  mark : h.Named c q.1.1
  unread : B.Unused c
  sent : Sent B c q.1.1.1 q.1.2 q.2.2

theorem holds (base : Base h L P) (kit : Built h D₀) (cert : Authorized flag B σ V)
    (req : Thick.Allowed B b e z₁) (w : W) :
    Holds B (h.socket b e) (item (boxAt h L P w D₀ V,request b e z₁)) := by
  refine ⟨req.shows,?_,(B.admit_socket (e := e) rfl req.live b req.shape).unused,
    delivered base kit cert req w⟩
  exact h.socket_named (e := e) rfl (B.known req.live) b req.shape

def classifyView : Formula Bit (classify (W := W)) := by
  change Formula Bit (fun z : Prompt W =>
    let l := label (guides z.1,z.2.1,z.2.2.1)
    (l.1,prime (z.1.2,l)))
  unfold guides
  fixed_formula [labelCode,primeCode]

def itemCode : Code (area (W := W)) item := by
  let u := Code.fixed (area (W := W)) classifyView
  let v : Code (area (W := W)) (fun z => z.2.2.2) := .fixed _ (f := fun z : Prompt W => z.2.2.2) (by fixed_formula)
  unfold item
  exact u.both (v.both (Correct.print (W := W)))

variable {I J₁ : Item} {H : Record}

def correction (z : RawSide × Record) :=
  let l := z.2.1
  let r := z.2.2
  let u := readRaw (z.1.1,l.2.1,r.2.1)
  let a := Contact.joinAt (l.1.1,r.1.1,u)
  let p := pulse (r.2.1,l.2.2.2)
  let q := if r.1.2 then interaction (z.1,r.1.1.1,l.2.1,r.2.1)
           else pulse (l.2.1,r.2.2.2)
  Rays.plus (Rays.plus (Rays.plus (p,q),a),u)

def correctCode : Formula Bit correction := by
  unfold correction
  fixed_formula [rawCode,Contact.joinCode,pulseCode,interactCode,Rays.plusCode]

def template (z : Record × Capture × Bit × Bit) :=
  let l := z.2.1.1
  let r := z.2.1.2
  let current := Rays.plus (Rays.inner (l.1,r.1),Rays.inner (l.2,r.1))
  let event := if z.1.2.1.2 then Rays.plus z.2.2 else
    Rays.plus (Rays.inner (l.1,r.2),Rays.inner (l.2,r.2))
  Rays.plus (current,event)

def templateCode : Formula Bit template := by
  unfold template
  fixed_formula [Rays.innerCode,Rays.plusCode]

def addenda (R : Forest) (V : Edition) (q : Item) (t : Rays.Print) :=
  Measure.across V.1 q.1.1.1 R q.2.1 t V.2.2.2

def compare (R : Forest) (V : Edition) (H : Record) (Ξ : Capture) :=
  template (H,Ξ,addenda R V H.2 Ξ.1.1,addenda R V H.2 Ξ.1.2) +
    correction (sheet R V,H)

theorem mix_parts (v : B.Version c o X) :
    Refresh.mix B.U (h.stencil c) X = Refresh.mix B.U (h.stencil c) 0 + X := by
  ext x
  by_cases mem : x ∈ B.U
  · simp [Refresh.mix,mem]
  have out : X x = 0 := not_not.mp (fun ne => mem (v.primary ne))
  simp [Refresh.mix,mem,out]

/-- The second offset stays sparse except at a busy physical exit.
In that case we query the complete offset in both mixed products. -/
structure Right (B : h.Bag) (c : h.Terminal) (q : Item) (V : Edition)
    (σ : ℕ → ℕ) (o : Option h.Peak) (Y : SignalSpace n m) : Prop where
  done : B.Version c o Y
  dot : ∀ {E : SignalSpace n m} {z₁ : Plugs.Units}, h.Shows z₁ E →
    (if q.1.2 then interaction (sheet a.rows V,q.1.1.1,z₁,q.2.1)
      else pulse (z₁,q.2.2.2)) = E ⬝ᵥ Y
  now : ∀ {C E : SignalSpace n m} {t₁ t₂ : Rays.Couple}, B.Carries t₁ C → B.Carries t₂ E →
    (if q.1.2 then
       Rays.plus (addenda a.rows V q (images σ n t₁),addenda a.rows V q (images σ n t₂))
     else
       Rays.plus (Rays.inner (images σ n t₁,images σ n q.2.2.2),
         Rays.inner (images σ n t₂,images σ n q.2.2.2))) =
      (C + E) ⬝ᵥ B.current *ᵥ Y

theorem chosen (cert : Authorized flag B σ V) (day : Tour.Realizes G B.activeAt rot σ)
    (left : Correct.Shape B c₁ o₁ g₁) (right : Holds B c₂ J₁)
    (tie : h.age c₁ + h.age c₂ = 2*k+1) :
    ∃ o Y, Right B c₂ J₁ V σ o Y ∧ Bag.Separated o₁ o := by
  cases out : J₁.1.2 with
  | false =>
    obtain ⟨o,Y,v,now,sh⟩ := right.sent.fresh
    rw [out] at sh
    refine ⟨o,Y,⟨v.ver,?_,?_⟩,left.apart sh tie⟩
    · intro E z₁ shown
      rw [out,ite_eq_right (by decide : ¬false=true)]
      exact dot_pulse shown now
    · intro C E t₁ t₂ u v
      rw [out,ite_eq_right (by decide : ¬false=true),add_dotProduct]
      exact congrArg₂ (· + ·) (B.stamped_product day u now) (B.stamped_product day v now)
  | true =>
    obtain ⟨J,busy,eq,full⟩ := right.sent.full out
    refine ⟨none,B.offset c₂,⟨.full,?_,?_⟩,fun _ _ ne => by cases ne⟩
    · intro E z₁ shown
      rw [out,ite_eq_left rfl,eq,← full]
      exact interaction_eq cert busy shown right.raw
    · intro C E t₁ t₂ u v
      rw [out,ite_eq_left rfl,← full,add_dotProduct]
      unfold addenda
      rw [eq]
      exact congrArg₂ (· + ·) (cert.ready.across busy right.raw u)
        (cert.ready.across busy right.raw v)

theorem fixed_portion (left : Holds B c₁ I) (right : Holds B c₂ J₁)
    (tie : h.age c₁ + h.age c₂ = 2*k+1)
    (car : B.Carries I.2.2.2 X) (chosen : Right B c₂ J₁ V σ o₂ Y) :
    correction (sheet a.rows V,I,J₁) =
      X ⬝ᵥ h.stencil c₂ + h.stencil c₁ ⬝ᵥ Y + h.plate c₁ c₂ +
        h.stencil c₁ ⬝ᵥ h.K0 *ᵥ h.stencil c₂ := by
  have p : readRaw (a.rows,I.2.1,J₁.2.1) = h.rawProduct c₁ c₂ :=
    raw_eq left.raw right.raw
  dsimp only [correction,sheet,Rays.plus]
  rw [p,left.mark.joined right.mark tie,dot_pulse right.raw car,dotProduct_comm (h.stencil c₂)]
  rw [show (a.rows,V.2.1.1,V.2.1.2.1) = sheet a.rows V from rfl,
    chosen.dot left.raw]
  rfl

theorem exact_pair (base : Base h L P) (cert : Authorized flag B σ V)
    (day : Tour.Realizes G B.activeAt rot σ)
    (left : Holds B c₁ I) (right : Holds B c₂ J₁) (tie : h.age c₁ + h.age c₂ = 2*k+1) :
    compare a.rows V (I,J₁) (photo σ n I,photo σ n J₁) = B.table c₁ c₂ := by
  obtain ⟨o,X,version,car,sh⟩ := left.sent.fresh
  obtain ⟨p,Y,g,apart⟩ := chosen cert day sh right tie
  rw [B.combined_value base.lineage left.unread right.unread tie version.ver g.done apart]
  unfold Bag.entryWith compare
  rw [fixed_portion left right tie car g,mix_parts version.ver,mix_parts g.done]
  rw [Matrix.mulVec_add,dotProduct_add]
  congr 1
  dsimp only [template,photo]
  change Rays.plus (_,_) + _ = _
  rw [g.now left.sent.old car]
  change (_ + _) + _ = _
  rw [B.stamped_product day left.sent.old right.sent.old,
    B.stamped_product day car right.sent.old]
  simp only [add_dotProduct]

end GMP.Panels.Thick.Joint
