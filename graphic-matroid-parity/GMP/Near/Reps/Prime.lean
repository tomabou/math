import GMP.Near.Reps.Fill

/-!
# Registering the roots for one new cut list

The permanent index contains the cross edges. Each numerical
epoch opens a separate temporary index, into which we register
the representative slots of every candidate product root.
-/

namespace GMP.Near.Reps

open GMP.Near.Cell GMP.Cost
open GMP.Near.Bins (Cuts)

def Requested (d : Chart) (c : Cuts) (a : ℕ) :=
  ∃ j < amount d c, number d.1 (product d c j) = a

def Inactive : Request := fun _ => False
def mergeReports (R T : Reports) : Reports := fun b => if b then T true else R false

def Rooted (d : Chart) (t : Sparse) (p : Palette) (c : Cuts)
    (R : Reports) (k : ℕ) :=
  ∀ j < k, let q := product d c j
    ∀ i, Has (picks d t (q,root d.1)) i → Witness R p true (number d.1 q) i i

def frameAt (d : Chart) (t : Sparse) (c : Cuts) (j : ℕ) : Frame :=
  let q := product d c j
  (number d.1 q,picks d t (q,root d.1),(0,0),(0,0))

variable {d : Chart} {t : Sparse} {c : Cuts} {p : Palette} {R T : Reports}
  {Q : Request} {k : ℕ}

theorem Cache.close (h : Cache d p t Q R)
    (keep : ∀ z, R false z → T false z) : Cache d p t Inactive T := by
  refine ⟨h.size,?_⟩
  intro u g
  have z := h.data _ g
  refine ⟨z.summary,fun _ a => False.elim a,?_⟩
  intro pos i j hi hj
  obtain ⟨l,r,w⟩ := z.cross pos i j hi hj
  exact ⟨l,keep _ r,w⟩

theorem Cache.safe (h : Cache d p t Q R) (a : Proper d) (c : Cuts) (j : ℕ) :
    AllSafe d p (frameAt d t c j) := by
  have g : Cell.Legal d.1 (product d c j,root d.1) := ⟨valid_product a c j,a.exact.top⟩
  have z := (h.data _ g).summary.located g
  exact safe_all z (Located.none d p _) (Located.none d p _)

theorem Rooted.next (h : Rooted d t p c R k) (f : Extends R T) (hk : k < amount d c)
    (q : ∀ a, Requested d c a → Q a) (sent : Sent Q T p (frameAt d t c k)) :
    Rooted d t p c T (k+1) := by
  intro j hj _ i hi
  rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|lt
  · exact sent.rep (q _ ⟨_,hk,rfl⟩) hi
  exact (h _ lt i hi).extend f

theorem Rooted.activate (h : Rooted d t p c T (amount d c)) (a : Proper d)
    (old : Cache d p t Q R) : Cache d p t (Requested d c) (mergeReports R T) := by
  refine ⟨old.size,?_⟩
  rintro ⟨q,b⟩ g
  have z := old.data _ g
  refine ⟨z.summary,?_,?_⟩
  · change b = root d.1 → Requested d c (number d.1 q) → _
    rintro rfl ⟨i,hi,eq⟩ j hj
    have eq' : product d c i = q := (valid_product a c i).recover.symm.trans
      ((congrArg (productAt d.1) eq).trans g.1.recover)
    subst q
    obtain ⟨l,r,w⟩ := h _ hi j hj
    exact ⟨l,r,w⟩
  intro pos i j hi hj
  obtain ⟨l,r,w⟩ := z.cross pos i j hi hj
  exact ⟨l,r,w⟩

end GMP.Near.Reps

namespace GMP.Near.Reps.Prime

open GMP.Near.Cell GMP.Cost GMP.Near.Fixed GMP.Near.Micro GMP.Queries.Digit
open GMP.Reduction.ArrayCode

abbrev Env (E : Type) := Mark.Input × E
abbrev Job (E : Type) := Env E × Palette × Sparse
abbrev Index (E : Type) := Job E × ℕ
abbrev Iter (E S : Type) := Index E × S

variable {E S : Type} (g : Sink (Env E) S)

def width (x : Index E) := x.1.1.1.1.1.1
def chosen (x : Index E) := Mark.chosen (x.1.1.1,x.2)

def pick : Code width (chosen (E := E)) := by
  have pre : Move Bit (fun z : Index E => ((z.1.1.2,z.1.2),z.1.1.1,z.2)) := by certify_cost
  have post : Move Bit (fun z : (E × Palette × Sparse) × Mark.Visit =>
      (((z.2.1,z.1.1),z.1.2),z.2.2)) := by certify_cost
  exact Geo.focus Mark.chosenCode pre post (fun _ => rfl) (fun _ => le_rfl)

def prepare (v : Index E × Box) : Frame :=
  let s := v.1.1.1.1.1.1
  let u := (v.2,root s)
  (number s v.2,lookup (s,u,v.1.1.2.2),(0,0),(0,0))

def code : Code width (fun x : Index E =>
    frameAt x.1.1.1.1 x.1.2.2 x.1.1.1.2 x.2) :=
  pick.after (g := prepare) (by fixed_formula [lookupFormula])

def commit (v : Iter E S × Frame) :=
  g.run ((v.1.1.1.1,v.1.1.1.2.1,v.2),v.1.2)

theorem checkedCommit : Checked Bit (fun x => keep x.1.1 (commit g x)) := by
  have pre : Move Bit (fun v : Iter E S × Frame =>
    ((v.1.1.1.2.2,v.1.1.2),(v.1.1.1.1,v.1.1.1.2.1,v.2),v.1.2)) := by certify_cost
  have post : Move Bit (fun v : (Sparse × ℕ) × Task (Env E) × S =>
    (((v.2.1.1,v.2.1.2.1,v.1.1),v.1.2),v.2.2)) := by certify_cost
  exact .output (.input pre (.frame g.checkedRun)) post

def step (x : Iter E S) := Cost.bind (code.run x.1) fun w => commit g (x,w)

theorem checkedStep : Checked Bit (fun x => keep x.1 (step g x)) :=
  .pipe (checkedLeft code.checked) (checkedCommit g)

def total (v : Job E) := Cell.amount v.1.1.1 v.1.1.2
def totalFormula : Formula Bit (total (E := E)) := by fixed_formula

def run (x : Job E × S) :=
  Cost.bind (totalFormula.run x.1) fun n => loop n (fun i y => step g ((x.1,i),y)) x.2

theorem checked : Checked Bit (fun x => keep x.1 (run g x)) := by
  have pre : Move Bit (fun v : ℕ × (Job E × ℕ) × S =>
      (v.2.1.2,(v.2.1.1,v.1),v.2.2)) := by certify_cost
  have post : Move Bit (fun v : ℕ × (Job E × ℕ) × S =>
      ((v.2.1.1,v.1),v.2.2)) := by certify_cost
  have it := Checked.output (.input pre (.frame (checkedStep g))) post
  exact letKeep (e := Prod.fst) (Formula.focus (.fst .arg) totalFormula).check
    (checkedDynamic (body := fun x i s => step g ((x,i),s)) it)

end GMP.Near.Reps.Prime

namespace GMP.Near.Reps.Prime

open GMP.Near.Cell GMP.Cost
open GMP.Near.Bins (Cuts)

variable {E S : Type} {d : Chart} {g : Sink (Env E) S} {L : Ledger S} {e : E}
  {A C D k t b : ℕ} {s : S} {p : Palette} {r : Sparse} {c : Cuts}
  {Q : Request} {R : Reports}

structure Bounds (E : Type) (C D : ℕ) : Prop where
  send : Overhead C
  count : ∀ x : Job E, (totalFormula.run x).2 ≤ C
  computed : ∀ x : Index E, (code.run x).2 ≤ C*(width x+1)^D

theorem bounded (E : Type) : ∃ C D, Bounds E C D := by
  obtain ⟨P,pa⟩ := overhead
  obtain ⟨Q,q⟩ := (totalFormula (E := E)).bounded
  obtain ⟨K,d,j⟩ := (code (E := E)).time
  exact ⟨P+Q+K,d,fun _ => (pa _).trans (by omega),fun _ => (q _).trans (by omega),
    fun x => (j x).trans (Nat.mul_le_mul_right _ (by omega))⟩

def job (d : Chart) (c : Cuts) (e : E) (p : Palette) (r : Sparse) : Job E := (((d,c),e),p,r)

def fee (A C D h : ℕ) := C*(h+1)^D+charges A C+1

def extra (d : Chart) (c : Cuts) := 6*amount d c

def Inv (L : Ledger S) (d : Chart) (p : Palette) (r : Sparse) (c : Cuts)
    (t k : ℕ) (s : S) (b : ℕ) :=
  Rooted d r p c (L.reports s) k ∧
    L.reserve p s (t+6*(amount d c-k)) b

theorem advance (m : Bounds E C D) (a : Proper d)
    (law : Law d g ((d,c),e) L A) (ask : ∀ x, Requested d c x → L.requested x)
    (v : Ready (Cell.length d) p) (h : Cache d p r Q R)
    (hk : k < amount d c) (old : Inv L d p r c t k s b) :
    let z := step g ((job d c e p r,k),s)
    ∃ b', Inv L d p r c t (k+1) z.1 b' ∧ z.2+b' ≤ b+fee A C D d.1.1 := by
  obtain ⟨u,res⟩ := old
  rw [show t+6*(amount d c-k) = t+6*(amount d c-(k+1))+6 by omega] at res
  obtain ⟨b',ready,pay,grow,sent⟩ := law.deliver m.send (h.safe a c k) v res
  have nxt := u.next grow hk ask sent
  simp only [step,Cost.bind,code.value,commit,job]
  refine ⟨b',⟨nxt,ready⟩,?_⟩
  have cost := m.computed (job d c e p r,k)
  simp only [width,job] at cost
  unfold fee
  omega

def price (A C D h : ℕ) := C+fee A C D h+5

theorem spec (m : Bounds E C D) (a : Proper d)
    (law : Law d g ((d,c),e) L A) (ask : ∀ x, Requested d c x → L.requested x)
    (v : Ready (Cell.length d) p) (h : Cache d p r Q R)
    (initial : L.reserve p s (t+extra d c) b) :
    let z := run g (job d c e p r,s)
    ∃ b', Cache d p r (Requested d c) (mergeReports R (L.reports z.1)) ∧
      L.reserve p z.1 t b' ∧ z.2+b' ≤ b+price A C D d.1.1*(amount d c+1) := by
  have init : Inv L d p r c t 0 s b := ⟨fun _ hi => (Nat.not_lt_zero _ hi).elim,initial⟩
  obtain ⟨b',⟨ok,res⟩,cost⟩ := Color.paid_loop
    (n := amount d c) (c := fee A C D d.1.1)
    (f := fun k s => step g ((job d c e p r,k),s)) (Inv L d p r c t) init
    (fun _ hk _ _ o => advance m a law ask v h hk o)
  rw [Nat.sub_self,Nat.mul_zero,Nat.add_zero] at res
  simp only [run,Cost.bind,totalFormula.value]
  rw [show total (job d c e p r) = amount d c from rfl]
  refine ⟨b',ok.activate a h,res,?_⟩
  have count := m.count (job d c e p r)
  have le : amount d c*(fee A C D d.1.1+2) ≤ price A C D d.1.1*amount d c :=
    (Nat.mul_comm ..).trans_le (Nat.mul_le_mul_right _ (by unfold price; omega))
  rw [Nat.mul_succ]
  unfold price at *
  omega

end GMP.Near.Reps.Prime
