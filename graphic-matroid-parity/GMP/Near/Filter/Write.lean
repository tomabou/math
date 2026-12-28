import GMP.Near.Filter.Inference

/-!
# Preparing an endpoint pair for insertion
-/

namespace GMP.Near.Filter

open GMP.Cost GMP.Near.Fixed GMP.Near.Reps GMP.Queries.Digit GMP.Reduction.ArrayCode

abbrev Details := Cell.Chart × Sparse × Aggregate.Choice × Short.Columns
abbrev Scene (E : Type) := Details × E
abbrev Candidate (E : Type) := Work E × ℕ
abbrev Source := Cell.Chart × Palette × Message × ℕ

def basis : Reps.Layout Details := ⟨Prod.fst,.fst .arg⟩
def period : Reps.Layout Cell.Mark.Input := ⟨Prod.fst,.fst .arg⟩
def scene (E : Type) : Reps.Layout (Scene E) := ⟨fun v => v.1.1,.fst (.fst .arg)⟩

variable {E D : Type}

def source (a : Reps.Layout E) (v : Candidate E) : Source :=
  (a.chart v.1.1,v.1.2.1,v.1.2.2,v.2)

theorem readSource (a : Reps.Layout E) : View Bit (source a) :=
  .pair (.comp (.fst (.fst .arg)) a.view)
    (.pair (.fst (.snd (.fst .arg))) (.pair (.snd (.snd (.fst .arg))) (.snd .arg)))

def edgeAt (v : Source) :=
  let i := v.2.2.1.2.2.1-1
  let j := v.2.2.1.2.2.2-1
  let h := pigment (v.2.1,i)
  let k := pigment (v.2.1,j)
  edge v.1 i j h k v.2.2.2

def edgeFormula : Formula Bit edgeAt := by fixed_formula [pigmentFormula]

def edgeWriter (a : Reps.Layout E) : Index.Writer E :=
  Index.Reader.readFixed edgeSize (Formula.focus (readSource a) edgeFormula)

theorem edgeBounded (a : Reps.Layout E) :
    ∃ c, ∀ e d (u : Index.Plan) V, a.chart e = d → u.dim.k = edgeSize →
      Index.Encodes (edgeWriter a) d (permanent d u V) e c := by
  obtain ⟨c,h⟩ := Index.Reader.fixed edgeSize (Formula.focus (readSource a) edgeFormula)
  refine ⟨c,?_⟩
  rintro e _ u V rfl width p _ m _ _ _ _ _ _
  change Index.Reader.Returns _ _ u.dim.k _ _
  rw [width]
  exact h (e,p,m)

def extend (a : Reps.Layout D) (E : Type) : Reps.Layout (D × E) :=
  ⟨fun v => a.chart v.1,.comp (.fst .arg) a.view⟩

def repAt (v : Source) :=
  let i := v.2.2.1.2.2.1-1
  let h := pigment (v.2.1,i)
  if v.2.2.2 < 2 then h else coordinate (Cell.raw v.1 i) (v.2.2.2-2)

def repChannel (v : Source) :=
  let i := v.2.2.1.2.2.1-1
  (v.2.2.2-34,row v.1 i)

def repFormula : Formula Bit repAt := by fixed_formula [pigmentFormula]
def channelFormula : Formula Bit repChannel := by fixed_formula

end GMP.Near.Filter

namespace GMP.Near.Filter.Insert

open GMP.Cost GMP.Near.Fixed GMP.Near.Reps GMP.Queries.Digit GMP.Reduction.ArrayCode

abbrev Input (D E : Type) := Candidate (D × E)
abbrev Saved (D : Type) := D × (Palette × Message) × ℕ

variable {E D : Type} (a : Reps.Layout D) (p : Pack E)

def localCode := Micro.Code.fixed (fun _ => 0)
  (Formula.focus (readSource (extend a E)) repFormula)

def extra (x : Input D E) :=
  Cost.bind (channelFormula.run (source (extend a E) x)) fun t => p.axis (x.1.1.2,t)

theorem checkedExtra : Checked Bit (fun x => keep x (extra a p x)) := by
  have pre : Move Bit (fun x : Input D E × ℕ × Bins.Row =>
      ((x.1.1.1.1,x.1.1.2,x.1.2),x.1.1.1.2,x.2)) := by certify_cost
  have post : Move Bit (fun z : Saved D × Axis E × ℕ =>
      ((((z.1.1,z.2.1.1),z.1.2.1),z.1.2.2),z.2.2)) := by certify_cost
  exact letKeep (e := id) (.input (readSource (extend a E)) channelFormula.check)
    (.output (.input pre (.frame p.axis_checked)) post)

def channel (x : Input D E) :=
  branch (Cost.lt x.2 34) (fun _ => (localCode (E := E) a).run x) (fun _ => extra a p x)

def writer : Index.Writer (D × E) where
  count := repSize p.k
  read := channel a p
  check := branchKeep (e := id) (y := (localCode (E := E) a).run) (z := extra a p)
    (.idx .lt (.snd .arg) (.lit .index 34)) (localCode a).checked (checkedExtra a p)

end GMP.Near.Filter.Insert

namespace GMP.Near.Filter.Insert

open GMP.Cost GMP.Near.Reps

variable {E D : Type} {a : Reps.Layout D} {p : Pack E} {v : D} {e : E}
  {s : Palette} {m : Message} {i j k M C : ℕ} {d : Cell.Chart}
  {u : Index.Plan} {f : Descriptor}

structure Bounds (a : Reps.Layout D) (E : Type) (M : ℕ) : Prop where
  localPart : ∀ x : Input D E, ((localCode a).run x).2 ≤ M
  userPart : ∀ x, (channelFormula.run x).2 ≤ M

theorem bounded (a : Reps.Layout D) (E : Type) : ∃ M, Bounds a E M := by
  obtain ⟨A,k,h⟩ := (localCode (E := E) a).time
  obtain ⟨B,r⟩ := channelFormula.bounded
  refine ⟨A+B,?_,fun _ => (r _).trans (by omega)⟩
  intro x
  have pay : ((localCode a).run x).2 ≤ A := by simpa using h x
  omega

def fee (C M : ℕ) := C+M+3

theorem inside (b : Bounds a E M) (eq : a.chart v = d) (mode : Encoding p d e f C)
    (x : m.2.2.1 = i+1) (hi : i < Cell.length d) (hk : k < repSize p.k) :
    let y := channel a p (((v,e),s,m),k)
    y.1 = Index.keys (rep d f) s (stamp s m) k ∧ y.2 ≤ fee C M := by
  let z : Input D E := (((v,e),s,m),k)
  by_cases low : k < 34
  · have h := b.localPart z
    simp only [channel,branch,Cost.lt,decide_eq_true_eq,ite_eq_left low,
      (localCode a).value]
    refine ⟨?_,?_⟩
    · simp only [Index.keys,rep,stamp,repAt,source,extend,eq,ite_eq_left low]
      rfl
    change 1+((localCode a).run z).2+1 ≤ _
    unfold fee
    omega
  have lt : k-34 < p.k := by unfold repSize at hk; omega
  obtain ⟨right,pay⟩ := mode _ hi _ lt
  have extra := b.userPart (source (extend a E) z)
  simp only [channel,branch,Cost.lt,decide_eq_true_eq,ite_eq_right low,
    Insert.extra,Cost.bind,channelFormula.value]
  have lift : repChannel (source (extend a E) z) = (k-34,row d i) := by
    simp only [z,repChannel,source,extend,eq,x,Nat.add_sub_cancel]
  refine ⟨?_,?_⟩
  · simp only [Index.keys,rep,stamp,ite_eq_right low,ite_eq_right (by omega : ¬k < 2),
      repChannel,source,extend,eq,x,Nat.add_sub_cancel]
    exact right
  change 1+((channelFormula.run (source (extend a E) z)).2+
    (p.axis (e,repChannel (source (extend a E) z))).2+1)+1 ≤ _
  rw [lift]
  unfold fee
  omega

theorem encodes (b : Bounds a E M) (eq : a.chart v = d) (width : u.dim.k = repSize p.k)
    (mode : Encoding p d e f C) :
    Index.Encodes (writer a p) d (transient d u f) (v,e) (fee C M) := by
  intro s _ m _ i j x _ good
  change Index.Reader.Returns _ _ u.dim.k _ _
  rw [width]
  exact ⟨rfl,fun _ hk => inside b eq mode x good.1.1 hk⟩

end GMP.Near.Filter.Insert
