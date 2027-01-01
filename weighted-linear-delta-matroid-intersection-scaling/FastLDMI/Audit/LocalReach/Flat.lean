import FastLDMI.Audit.Cache
import FastLDMI.TS2.Transfer.Survey
import FastLDMI.TS2.Oracle.Request
import FastLDMI.Audit.Sites.Flat
import FastLDMI.Audit.Sites.Callbacks

/-!
The type of a flat engine permits arbitrary callbacks. The closure below
describes the subset actually inserted into the list scanned by `Flat.ask`.
At every depth the evaluator is either the two-row scalar expression, or
the charged fill of the child answers followed by the paid term scan.
The latter carries a store constructed by the corresponding Gather run.
-/

open Finset Matrix LDMI
namespace FastLDMI.Audit.LocalReach
open Arms Arms.TF Sites TS2
noncomputable section

variable {V K : Type} [DecidableEq V] [Field K] {B : Matrix V V K} {h : V → V}
  {d : Axis V} {f : V → K} {k t : ℕ} {L : List (Flat.Line V K)}
  {A : Sites.Label V K} {P : List (Sites.Label V K)} {E : Engine V K}

/-- A finite tree of scalar operations, with a paid store at each internal node. -/
inductive Built : Engine V K → Prop
  | pair (X : Site V K) (i : V) : Built (TF.leaf X i)
  | rows {n t : ℕ} {U : List (Entry V K)} {a : Cache.Store V}
      (J : List (Dag.Label (Fin n) K)) {keys : List (Fetch.Key n)} :
      (∀ x ∈ U, Built x.api) → Cache.Fill U 0 keys a t →
      Built ⟨J.length,Sites.response U J,Cache.read a⟩

omit [DecidableEq V] in
theorem Built.five (b : Built E) {i t : ℕ} {q : List V} (u : E.fetch i q t) : t = 5 := by
  cases b <;> exact u.2

omit [DecidableEq V] in
theorem Built.positive (b : Built E) (r : V → K) : 0 < (E.eval r).time := by
  cases b with
  | pair => exact Nat.succ_pos _
  | rows => exact Nat.succ_pos _

variable [DecidableEq K] {o : AxesOrder}

theorem installed (z : HarvestRows o h B k A E t) : Built E := by
  refine HarvestRows.rec
    (motive_1 := fun _ E _ _ => Built E)
    (motive_2 := fun _ U _ _ => ∀ x ∈ U, Built x.api)
    ?_ ?_ ?_ ?_ z
  · intro A E t _ y
    cases y
    exact .pair _ _
  · intro A E P U m b t _ _ _ g ih
    cases g with
    | run _ _ v =>
      cases v with
      | @store S j D t u w =>
        obtain ⟨a,c,e⟩ := Cache.cached w
        have eq {n : ℕ} (J : List (Dag.Label (Fin n) K)) :
            Fetch.table U J D = ⟨J.length,Sites.response U J,Cache.read a⟩ := by
          have q : Sites.response U J = TF.applyAll U J := by
            funext r
            simp only [Sites.response,TF.applyAll,fill_exact]
          rw [e,q]
          rfl
        rw [eq]
        exact .rows _ ih c
  · simp
  intro A E P U s t _ _ i j
  exact List.forall_mem_cons.mpr ⟨i,j⟩

/-- This includes the exact clock of every `fetch` in the `emit` loop.
The callback itself costs five operations, with one dispatch on top. -/
structure Paid (E : Engine V K) : Prop where
  built : Built E
  unique : TF.Unique E
  read : ∀ i : ℕ, i < E.width →
    E.fetch i (Flat.fetch ⟨E,unique⟩ i).val 5 ∧ (Flat.fetch ⟨E,unique⟩ i).time = 6

variable [Fintype V]

theorem Paid.positive (z : Paid E) (r : V → K) : 2 ≤ (Flat.eval E r).time := by
  rw [(Flat.eval_eq E r).2]
  exact Nat.add_le_add_left (z.built.positive r) _

theorem paid (e : Fintype.card V ≤ 2^k) (a : InFrame d h B A)
    (z : HarvestRows standardOrder h B k A E t) : Paid E := by
  have b := installed z
  have c := harvest_drop e z a
  obtain ⟨_,⟨n,F,_,g⟩,_,u⟩ := (Fetch.builds d a.clean a.active e).2 E t c
  refine ⟨b,u,?_⟩
  intro i l
  rw [g.size] at l
  obtain ⟨q,j,y⟩ := g.exists_fetch ⟨i,l⟩
  have h : E.fetch i q 5 := (b.five y) ▸ y
  obtain ⟨v,w⟩ := Pulse.call_run (p:=E.fetch) (x:=i) u [] h
  change E.fetch i (Pulse.call E.fetch u i []).val 5 ∧
    (Pulse.call E.fetch u i []).time = 6
  rw [v,w]
  exact ⟨h,rfl⟩

/-- Each push keeps exactly the previous lines as its tail. Therefore
this invariant applies to every intermediate list inspected by ask. -/
theorem line_paid (e : Fintype.card V ≤ 2^k) (z : LineRows h B k P L t)
    (a : ∀ X ∈ P, InFrame d h B X) : ∀ x ∈ L, Paid x.1 := by
  induction z with
  | nil => simp
  | @cons X P L t J i _ y ih =>
    change ∀ x ∈ ((J.val,_) :: L : List (Flat.Line V K)), Paid x.1
    exact List.forall_mem_cons.mpr ⟨paid e (a X (.head _)) y,
      ih (fun _ m => a _ (.tail _ m))⟩

/-- The list in the actual flat assembly. Only the caller's clean-form
and dimension hypotheses are needed, with no engine supplied as input. -/
theorem reached (d : Axis V) (f : V → K) (c : Clean h B univ)
    (e : Fintype.card V ≤ 2^k) :
    ∀ x ∈ (Flat.build d h B k (Flat.pour d h B f).val).val, Paid x.1 := by
  obtain ⟨P,u,j,p⟩ := Coordinates.poured d f c
  obtain ⟨Q,q,rfl⟩ := pour_pad p
  rw [← Sites.whole] at q
  obtain ⟨a,v,_⟩ := flat_link c q
  rw [v]
  exact line_paid e (line_pad e a) a

open Polar Bundle Global.Finder

/-- The portion of Flat.query preceding flattening. -/
def safe {I : Type} (p : Strip.Rig I V) (h : V → V) (B : Matrix V V K) (f : V → K) :=
  ∀ x ∈ (Flat.build p.u h B p.l (Flat.pour p.u h B f).val).val, Paid x.1

/-- Actual arguments of the ordinary `Oracle.light` branch. -/
theorem light {m n : ℕ} {p : Strip.Rig (Fin n) (Recursive.Labels m)}
    {B : Recursive.PairTable m K} (g : p.Good) (v : Recursive.Legal B)
    (α : Recursive.Labels m → K) :
    safe p (Oracle.plain p.u).val B α := by
  rw [Oracle.plain_val]
  exact reached p.u α (Oracle.clean v) ((Strip.dimension p.α).le.trans g.size)

/-- Actual arguments of `Transfer.survey`, reached after recursive harvest. -/
theorem survey {I : Type} [Fintype I] [DecidableEq I] {p : Strip.Rig I (V ⊕ V)}
    {s : Slots V} (g : p.Good) (v : s.Pure B) (u : s.usable = univ) (k : V) :
    let r := (Pulse.read B k).val
    let y := (Transfer.family p.u).val
    let e := (Pulse.tab p.u (Transfer.pointer s.hub)).val
    safe p y (Projection.clip p.u e B).val (Projection.pull p.u e r).val := by
  have w : (Pulse.tab p.u (Transfer.pointer s.hub)).val = Star.pointer s.hub := by
    simp only [Pulse.tab_val,Transfer.pointer_val]
  simp only [Transfer.family_val,w]
  exact reached p.u _ (Transfer.clean v u) ((Strip.dimension p.α).le.trans g.size)

end
end FastLDMI.Audit.LocalReach
